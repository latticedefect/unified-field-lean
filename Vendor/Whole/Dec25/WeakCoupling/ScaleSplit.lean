import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The twist cost, split exactly over the scales

The cost of a twist is a mean minus a variance: `A - Var[X]`, with `A` the mean second derivative of the action along the twist (at most `β`) and `X`
the twist current, the first derivative. This is ym_gap's `StiffnessIteration.cellStiff`. Averaging the links over larger and larger blocks gives a chain
of σ-algebras `F 0 ≥ F 1 ≥ …`, each of what is still seen after `k` block steps. No effective action is used: every mean below is a mean in the original
measure.

* `drop μ F X k`: the variance that step `k` averages away, `E[Var(E[X | F k] | F (k+1))]`. It is never negative (`drop_nonneg`).
* **`cost_split`**: `A - Var[X] = A - E[Var(X | F 0)] - ∑_{k<n} drop k - Var[E[X | F n]]`, an equality. So the drops of different scales add.
* **`trial_le_drop`**: any function `Y` seen at step `k` bounds the drop below: `(∫ X (Y - E[Y | F (k+1)]))² ≤ drop k · E[Var(Y | F (k+1))]`.
  `X` is the original current, not its average. `trial_self`: `Y = E[X | F k]` gives equality, so nothing is lost by using trial functions.
* **`cost_le_of_trials`**: one trial function for each of `n` scales, each worth at least `σ`, gives cost at most `A - n σ`.
* `scales_le`: a cost that is not negative allows at most `A/σ` such scales.
* **`gibbs_cost_le_of_trials`**: the same for a weight `e^{-β E}` over a reference measure, with the expression of `cellStiff`.
* `antitone_blocks`: block maps `b (k+1) = step k ∘ b k` give such a chain.

**What is open.** For Wilson's theory: a trial function at every scale worth a fixed `σ > 0`, uniformly in the coupling. That is ym_gap's `ShellDropAt`
with its size read as a variance, and it is not proved here. Computed, not proved (2026-12-25): for two plaquettes
averaged into one, with the current `β (T·P₁ + T·P₂)` of a fixed direction `T`, the drop tends to `2` for SU(2) as `β → ∞` (1.9998 at `β = 1024`) and to
zero like `1/(4β)` for U(1). The split is Pythagoras for conditional expectations (Mathlib's
`integral_condVar_add_variance_condExp`, once for each scale).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ScaleSplit

open MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- The variance of the current that step `k` averages away. -/
def drop (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω) (X : Ω → ℝ) (k : ℕ) : ℝ :=
  ∫ ω, (Var[μ[X | F k]; μ | F (k + 1)]) ω ∂μ

/-- Block maps, each a function of the one before, see less and less. -/
theorem antitone_blocks {S : ℕ → Type*} [∀ k, MeasurableSpace (S k)] (b : ∀ k, Ω → S k) (step : ∀ k, S k → S (k + 1))
    (hstep : ∀ k, Measurable (step k)) (hb : ∀ k, b (k + 1) = step k ∘ b k) :
    Antitone (fun k => MeasurableSpace.comap (b k) inferInstance) := by
  refine antitone_nat_of_succ_le fun k => ?_
  show MeasurableSpace.comap (b (k + 1)) inferInstance ≤ MeasurableSpace.comap (b k) inferInstance
  rw [hb k, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (hstep k).comap_le

section Chain

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {m m' : MeasurableSpace Ω}

omit [IsProbabilityMeasure μ] in
lemma condVar_integral_nonneg (Z : Ω → ℝ) : 0 ≤ ∫ ω, (Var[Z; μ | m]) ω ∂μ :=
  integral_nonneg_of_ae (condExp_nonneg (Filter.Eventually.of_forall fun ω => by
    simp only [Pi.zero_apply, Pi.pow_apply]; positivity))

omit [IsProbabilityMeasure μ] in
theorem drop_nonneg (F : ℕ → MeasurableSpace Ω) (k : ℕ) : 0 ≤ drop μ F X k := condVar_integral_nonneg _

/-- One step: the variance seen at `m'` is what is averaged away on passing to `m`, plus what is still seen at `m`. -/
theorem variance_step (h : m ≤ m') (hm' : m' ≤ m₀) (hX : MemLp X 2 μ) :
    Var[μ[X | m']; μ] = (∫ ω, (Var[μ[X | m']; μ | m]) ω ∂μ) + Var[μ[X | m]; μ] := by
  rw [← integral_condVar_add_variance_condExp (h.trans hm') (hX.condExp one_le_two)]
  congr 1
  exact variance_congr (condExp_condExp_of_le h hm')

theorem variance_chain {F : ℕ → MeasurableSpace Ω} (hF : Antitone F) (h0 : F 0 ≤ m₀) (hX : MemLp X 2 μ) (n : ℕ) :
    Var[μ[X | F 0]; μ] = (∑ k ∈ range n, drop μ F X k) + Var[μ[X | F n]; μ] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, variance_step (hF n.le_succ) ((hF n.zero_le).trans h0) hX, drop]
    ring

/-- **The twist cost, split exactly over the scales.** -/
theorem cost_split {F : ℕ → MeasurableSpace Ω} (hF : Antitone F) (h0 : F 0 ≤ m₀) (hX : MemLp X 2 μ) (A : ℝ) (n : ℕ) :
    A - Var[X; μ] =
      A - (∫ ω, (Var[X; μ | F 0]) ω ∂μ) - (∑ k ∈ range n, drop μ F X k) - Var[μ[X | F n]; μ] := by
  rw [← integral_condVar_add_variance_condExp h0 hX, variance_chain hF h0 hX n]
  ring

theorem cost_le_sub_drops {F : ℕ → MeasurableSpace Ω} (hF : Antitone F) (h0 : F 0 ≤ m₀) (hX : MemLp X 2 μ) (A : ℝ) (n : ℕ) :
    A - Var[X; μ] ≤ A - ∑ k ∈ range n, drop μ F X k := by
  have h1 := condVar_integral_nonneg (μ := μ) (m := F 0) X
  have h2 := variance_nonneg (μ[X | F n]) μ
  rw [cost_split hF h0 hX A n]
  linarith

/-! ### Trial functions -/

lemma integral_mul_sub_condExp_zero (hm : m ≤ m₀) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, (μ[X | m]) ω * (Y ω - (μ[Y | m]) ω) ∂μ = 0 := by
  have hXm : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have hYm : MemLp (μ[Y | m]) 2 μ := hY.condExp one_le_two
  have hZ : MemLp (Y - μ[Y | m]) 2 μ := hY.sub hYm
  have hprod : Integrable (μ[X | m] * (Y - μ[Y | m])) μ := hXm.integrable_mul hZ
  have h1 : μ[μ[X | m] * (Y - μ[Y | m]) | m] =ᵐ[μ] 0 := by
    have ha := condExp_mul_of_aestronglyMeasurable_left (m := m) (μ := μ)
      stronglyMeasurable_condExp.aestronglyMeasurable hprod (hZ.integrable one_le_two)
    have hb := condExp_sub (hY.integrable one_le_two) (hYm.integrable one_le_two) m
    have hc := condExp_condExp_of_le (μ := μ) (f := Y) (le_refl m) hm
    filter_upwards [ha, hb, hc] with ω h₁ h₂ h₃
    rw [h₁, Pi.mul_apply, h₂, Pi.sub_apply, h₃]
    simp
  calc ∫ ω, (μ[X | m]) ω * (Y ω - (μ[Y | m]) ω) ∂μ
      = ∫ ω, (μ[μ[X | m] * (Y - μ[Y | m]) | m]) ω ∂μ := (integral_condExp hm).symm
    _ = 0 := by rw [integral_congr_ae h1]; simp

/-- Against a centred function seen at `m'`, the original current and the part averaged away have the same mean. -/
theorem integral_mul_centred (h : m ≤ m') (hm' : m' ≤ m₀) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hYm : AEStronglyMeasurable[m'] Y μ) :
    ∫ ω, X ω * (Y ω - (μ[Y | m]) ω) ∂μ =
      ∫ ω, ((μ[X | m']) ω - (μ[X | m]) ω) * (Y ω - (μ[Y | m]) ω) ∂μ := by
  have hZ : MemLp (Y - μ[Y | m]) 2 μ := hY.sub (hY.condExp one_le_two)
  have hZm : AEStronglyMeasurable[m'] (Y - μ[Y | m]) μ :=
    hYm.sub (stronglyMeasurable_condExp.mono h).aestronglyMeasurable
  have hX' : MemLp (μ[X | m']) 2 μ := hX.condExp one_le_two
  have hXm : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have h1 : ∫ ω, X ω * (Y ω - (μ[Y | m]) ω) ∂μ = ∫ ω, (μ[X | m']) ω * (Y ω - (μ[Y | m]) ω) ∂μ := by
    have ha := condExp_mul_of_aestronglyMeasurable_right (m := m') (μ := μ) hZm (hX.integrable_mul hZ)
      (hX.integrable one_le_two)
    calc ∫ ω, X ω * (Y ω - (μ[Y | m]) ω) ∂μ
        = ∫ ω, (μ[X * (Y - μ[Y | m]) | m']) ω ∂μ := (integral_condExp hm').symm
      _ = _ := integral_congr_ae ha
  have h2 := integral_mul_sub_condExp_zero (h.trans hm') hX hY
  have i1 : Integrable (fun ω => (μ[X | m']) ω * (Y ω - (μ[Y | m]) ω)) μ := hX'.integrable_mul hZ
  have i2 : Integrable (fun ω => (μ[X | m]) ω * (Y ω - (μ[Y | m]) ω)) μ := hXm.integrable_mul hZ
  rw [h1]
  calc ∫ ω, (μ[X | m']) ω * (Y ω - (μ[Y | m]) ω) ∂μ
      = ∫ ω, (μ[X | m']) ω * (Y ω - (μ[Y | m]) ω) ∂μ - ∫ ω, (μ[X | m]) ω * (Y ω - (μ[Y | m]) ω) ∂μ := by
        rw [h2, sub_zero]
    _ = _ := by rw [← integral_sub i1 i2]; congr 1; ext ω; ring

omit [IsProbabilityMeasure μ] in
lemma sq_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
  have i1 : Integrable (fun ω => f ω ^ 2) μ := hf.integrable_sq
  have i2 : Integrable (fun ω => g ω ^ 2) μ := hg.integrable_sq
  have i3 : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  have key : ∀ t : ℝ, 0 ≤ (∫ ω, g ω ^ 2 ∂μ) * (t * t) + (2 * ∫ ω, f ω * g ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have h1 : ∫ ω, (f ω + t * g ω) ^ 2 ∂μ =
        (∫ ω, g ω ^ 2 ∂μ) * (t * t) + (2 * ∫ ω, f ω * g ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := by
      have e : (fun ω => (f ω + t * g ω) ^ 2) = fun ω => (t * t) * g ω ^ 2 + (2 * t) * (f ω * g ω) + f ω ^ 2 := by
        ext ω; ring
      have j2 : Integrable (fun ω => (t * t) * g ω ^ 2) μ := i2.const_mul _
      have j3 : Integrable (fun ω => (2 * t) * (f ω * g ω)) μ := i3.const_mul _
      have j : Integrable (fun ω => (t * t) * g ω ^ 2 + (2 * t) * (f ω * g ω)) μ := j2.add j3
      rw [e, integral_add j i1, integral_add j2 j3, integral_const_mul, integral_const_mul]
      ring
    rwa [h1] at h0
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith

lemma integral_condVar_eq (hm : m ≤ m₀) (Z : Ω → ℝ) :
    ∫ ω, (Var[Z; μ | m]) ω ∂μ = ∫ ω, (Z ω - (μ[Z | m]) ω) ^ 2 ∂μ := integral_condExp hm

lemma integral_condVar_condExp (h : m ≤ m') (hm' : m' ≤ m₀) :
    ∫ ω, (Var[μ[X | m']; μ | m]) ω ∂μ = ∫ ω, ((μ[X | m']) ω - (μ[X | m]) ω) ^ 2 ∂μ := by
  rw [integral_condVar_eq (h.trans hm')]
  refine integral_congr_ae ?_
  filter_upwards [condExp_condExp_of_le (μ := μ) (f := X) h hm'] with ω hω
  rw [hω]

/-- **A trial function bounds the drop of its scale from below.** -/
theorem trial_le_drop {F : ℕ → MeasurableSpace Ω} (hF : Antitone F) (h0 : F 0 ≤ m₀) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {k : ℕ} (hYk : AEStronglyMeasurable[F k] Y μ) :
    (∫ ω, X ω * (Y ω - (μ[Y | F (k + 1)]) ω) ∂μ) ^ 2 ≤ drop μ F X k * ∫ ω, (Var[Y; μ | F (k + 1)]) ω ∂μ := by
  have hk : F (k + 1) ≤ F k := hF k.le_succ
  have hk0 : F k ≤ m₀ := (hF k.zero_le).trans h0
  rw [integral_mul_centred hk hk0 hX hY hYk, drop, integral_condVar_condExp hk hk0, integral_condVar_eq (hk.trans hk0)]
  exact sq_integral_mul_le ((hX.condExp one_le_two).sub (hX.condExp one_le_two)) (hY.sub (hY.condExp one_le_two))

/-- With the averaged current as the trial function the bound is an equality: both sides are the square of the drop. -/
theorem trial_self {F : ℕ → MeasurableSpace Ω} (hF : Antitone F) (h0 : F 0 ≤ m₀) (hX : MemLp X 2 μ) (k : ℕ) :
    ∫ ω, X ω * ((μ[X | F k]) ω - (μ[μ[X | F k] | F (k + 1)]) ω) ∂μ = drop μ F X k := by
  have hk : F (k + 1) ≤ F k := hF k.le_succ
  have hk0 : F k ≤ m₀ := (hF k.zero_le).trans h0
  rw [integral_mul_centred hk hk0 hX (hX.condExp one_le_two) stronglyMeasurable_condExp.aestronglyMeasurable, drop,
    integral_condVar_condExp hk hk0]
  refine integral_congr_ae ?_
  filter_upwards [condExp_condExp_of_le (μ := μ) (f := X) hk hk0] with ω hω
  rw [hω]; ring

/-- A scale averages nothing away exactly when the current was already a function of the coarser field. -/
theorem drop_eq_zero_iff {F : ℕ → MeasurableSpace Ω} (hF : Antitone F) (h0 : F 0 ≤ m₀) (hX : MemLp X 2 μ) (k : ℕ) :
    drop μ F X k = 0 ↔ μ[X | F k] =ᵐ[μ] μ[X | F (k + 1)] := by
  have hk : F (k + 1) ≤ F k := hF k.le_succ
  have hk0 : F k ≤ m₀ := (hF k.zero_le).trans h0
  have hi : Integrable (fun ω => ((μ[X | F k]) ω - (μ[X | F (k + 1)]) ω) ^ 2) μ :=
    ((hX.condExp one_le_two).sub (hX.condExp one_le_two)).integrable_sq
  rw [drop, integral_condVar_condExp hk hk0, integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hi]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp hω)
  · intro h
    filter_upwards [h] with ω hω
    simp [hω]

/-! ### The cost after `n` scales -/

/-- **One trial function for each scale, each worth at least `σ`, lowers the cost by `n σ`.** -/
theorem cost_le_of_trials {F : ℕ → MeasurableSpace Ω} (hF : Antitone F) (h0 : F 0 ≤ m₀) (hX : MemLp X 2 μ) (A σ : ℝ) (n : ℕ)
    (Y : ℕ → Ω → ℝ) (hY : ∀ k < n, MemLp (Y k) 2 μ) (hYm : ∀ k < n, AEStronglyMeasurable[F k] (Y k) μ)
    (hv : ∀ k < n, 0 < ∫ ω, (Var[Y k; μ | F (k + 1)]) ω ∂μ)
    (hσ : ∀ k < n, σ * (∫ ω, (Var[Y k; μ | F (k + 1)]) ω ∂μ) ≤ (∫ ω, X ω * (Y k ω - (μ[Y k | F (k + 1)]) ω) ∂μ) ^ 2) :
    A - Var[X; μ] ≤ A - n * σ := by
  refine (cost_le_sub_drops hF h0 hX A n).trans ?_
  have h : ∑ _k ∈ range n, σ ≤ ∑ k ∈ range n, drop μ F X k := by
    refine sum_le_sum fun k hk => ?_
    have hkn := mem_range.mp hk
    exact le_of_mul_le_mul_right ((hσ k hkn).trans (trial_le_drop hF h0 hX (hY k hkn) (hYm k hkn))) (hv k hkn)
  rw [sum_const, card_range, nsmul_eq_mul] at h
  linarith

/-- A cost that is not negative leaves room for at most `A/σ` scales with a drop of `σ`. -/
theorem scales_le {F : ℕ → MeasurableSpace Ω} (hF : Antitone F) (h0 : F 0 ≤ m₀) (hX : MemLp X 2 μ) {A σ : ℝ} {n : ℕ}
    (hcost : 0 ≤ A - Var[X; μ]) (hσ : ∀ k < n, σ ≤ drop μ F X k) : n * σ ≤ A := by
  have h1 := cost_le_sub_drops hF h0 hX A n
  have h : ∑ _k ∈ range n, σ ≤ ∑ k ∈ range n, drop μ F X k := sum_le_sum fun k hk => hσ k (mem_range.mp hk)
  rw [sum_const, card_range, nsmul_eq_mul] at h
  linarith

end Chain

/-! ### A Gibbs weight -/

/-- The mean under the weight `e^{-β E}` over `ν` (ym_gap's `StiffnessIteration.gibbsMean`). -/
def gibbsMean (ν : Measure Ω) (β : ℝ) (E f : Ω → ℝ) : ℝ :=
  (∫ ω, f ω * Real.exp (-β * E ω) ∂ν) / ∫ ω, Real.exp (-β * E ω) ∂ν

lemma gibbsMean_eq (ν : Measure Ω) (β : ℝ) (E f : Ω → ℝ) :
    gibbsMean ν β E f = ∫ ω, f ω ∂(ν.tilted fun ω => -β * E ω) := by
  rw [integral_tilted, gibbsMean, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  ring

/-- `β` times the mean curvature, minus `β²` times the variance of the current: the expression of ym_gap's `cellStiff`. -/
theorem gibbs_cost_eq {ν : Measure Ω} [NeZero ν] {β : ℝ} {E B L : Ω → ℝ} (hE : Integrable (fun ω => Real.exp (-β * E ω)) ν)
    (hL : MemLp L 2 (ν.tilted fun ω => -β * E ω)) :
    β * gibbsMean ν β E B - β ^ 2 * (gibbsMean ν β E (fun ω => L ω * L ω) - gibbsMean ν β E L * gibbsMean ν β E L) =
      β * gibbsMean ν β E B - Var[fun ω => β * L ω; ν.tilted fun ω => -β * E ω] := by
  have : IsProbabilityMeasure (ν.tilted fun ω => -β * E ω) := isProbabilityMeasure_tilted hE
  rw [variance_const_mul, variance_eq_sub hL, gibbsMean_eq ν β E L, gibbsMean_eq ν β E fun ω => L ω * L ω]
  have e : (∫ ω, (L ^ 2) ω ∂(ν.tilted fun ω => -β * E ω)) = ∫ ω, L ω * L ω ∂(ν.tilted fun ω => -β * E ω) := by
    congr 1; ext ω; simp [sq]
  rw [e]; ring

/-- **The cost of a twist in a Gibbs state, after `n` scales with a trial function each.** -/
theorem gibbs_cost_le_of_trials {ν : Measure Ω} [NeZero ν] {β : ℝ} {E B L : Ω → ℝ}
    (hE : Integrable (fun ω => Real.exp (-β * E ω)) ν) (hL : MemLp L 2 (ν.tilted fun ω => -β * E ω))
    {F : ℕ → MeasurableSpace Ω} (hF : Antitone F) (h0 : F 0 ≤ m₀) (σ : ℝ) (n : ℕ) (Y : ℕ → Ω → ℝ)
    (hY : ∀ k < n, MemLp (Y k) 2 (ν.tilted fun ω => -β * E ω))
    (hYm : ∀ k < n, AEStronglyMeasurable[F k] (Y k) (ν.tilted fun ω => -β * E ω))
    (hv : ∀ k < n, 0 < ∫ ω, (Var[Y k; ν.tilted fun ω => -β * E ω | F (k + 1)]) ω ∂(ν.tilted fun ω => -β * E ω))
    (hσ : ∀ k < n, σ * (∫ ω, (Var[Y k; ν.tilted fun ω => -β * E ω | F (k + 1)]) ω ∂(ν.tilted fun ω => -β * E ω)) ≤
      (∫ ω, β * L ω * (Y k ω - ((ν.tilted fun ω => -β * E ω)[Y k | F (k + 1)]) ω) ∂(ν.tilted fun ω => -β * E ω)) ^ 2) :
    β * gibbsMean ν β E B - β ^ 2 * (gibbsMean ν β E (fun ω => L ω * L ω) - gibbsMean ν β E L * gibbsMean ν β E L) ≤
      β * gibbsMean ν β E B - n * σ := by
  have : IsProbabilityMeasure (ν.tilted fun ω => -β * E ω) := isProbabilityMeasure_tilted hE
  rw [gibbs_cost_eq hE hL]
  exact cost_le_of_trials (μ := ν.tilted fun ω => -β * E ω) (X := fun ω => β * L ω) hF h0 (hL.const_mul β) _ σ n Y hY hYm hv hσ

end RH.ScaleSplit

end
