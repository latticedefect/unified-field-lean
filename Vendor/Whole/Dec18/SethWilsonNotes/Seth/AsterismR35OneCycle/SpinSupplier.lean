import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinMatrix
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.UnitaryTail
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpectrumInput

set_option autoImplicit false

open MeasureTheory

namespace R35

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A common measurable family at twice-spin k for both parts of the operator.
Only the two low representations need product identities and mode orthogonality. -/
structure SpinFamily (μ : Measure Ω) where
  U : ∀ k : ℕ, Ω → Matrix.unitaryGroup (Fin (k + 1)) ℂ
  meas : ∀ k i j, AEStronglyMeasurable (fun ω => U k ω i j) μ
  n12 : ℕ
  n1 : ℕ
  φ12 : Fin n12 → Ω → ℝ
  φ1 : Fin n1 → Ω → ℝ
  half : SpinProducts μ 2 (fun ω (a : Fin 2 × Fin 2) => U 1 ω a.1 a.2) φ12
  one : SpinProducts μ 3 (fun ω (a : Fin 3 × Fin 3) => U 2 ω a.1 a.2) φ1

/-- Low arrays use the raw entries Uᵢⱼ, while the high arrays use √d Uᵢⱼ.
The physical mass m therefore always corresponds to normalized coefficients. -/
structure SpinCoefficients (E : Type*) [NormedAddCommGroup E] (m : ℕ → ℝ) where
  half : Fin 2 × Fin 2 → E
  one : Fin 3 × Fin 3 → E
  high : ∀ n : ℕ, Fin (n + 4) × Fin (n + 4) → E
  half_mass : (∑ i, ‖half i‖ ^ 2) = 2 * m 1
  one_mass : (∑ i, ‖one i‖ ^ 2) = 3 * m 2
  high_mass : ∀ n, (∑ i, ‖high n i‖ ^ 2) = m (n + 3)

namespace SpinCoefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure Ω} {m : ℕ → ℝ} (C : SpinCoefficients E m) (F : SpinFamily μ)

def halfValue (ω : Ω) : E := ∑ i : Fin 2 × Fin 2, F.U 1 ω i.1 i.2 • C.half i

def oneValue (ω : Ω) : E := ∑ i : Fin 3 × Fin 3, F.U 2 ω i.1 i.2 • C.one i

def highValue (n : ℕ) (ω : Ω) : E := unitaryMode (F.U (n + 3) ω) (C.high n)

def tail (ω : Ω) : E := ∑' n, C.highValue F n ω

def magnitude (ω : Ω) : ℝ := ‖C.halfValue F ω + C.oneValue F ω + C.tail F ω‖

private theorem highValue_le (ω : Ω) (n : ℕ) :
    ‖C.highValue F n ω‖ ≤ ((n : ℝ) + 4) * Real.sqrt (m (n + 3)) :=
  unitaryMode_tail (F.U (n + 3) ω) (C.high n) (C.high_mass n).le

variable [CompleteSpace E] {w : ℕ → ℝ} {c p : ℝ}

/-- The expansion converges absolutely for every point, even outside the
full-measure set on which the low product identities hold. -/
theorem high_summable (W : SpinWeights w c) (hn : ∀ k, 0 ≤ m k)
    (hs : Summable (fun n => w n * m (n + 3))) (ω : Ω) :
    Summable (fun n => ‖C.highValue F n ω‖) ∧ Summable (fun n => C.highValue F n ω) := by
  have h := W.modes hn hs (u := fun n => C.highValue F n ω) (C.highValue_le F ω)
  exact ⟨h.1, h.2.1⟩

private theorem tail_meas : AEStronglyMeasurable (C.tail F) μ := by
  apply AEStronglyMeasurable.tsum (f := C.highValue F)
  intro n
  unfold highValue unitaryMode
  refine Finset.aestronglyMeasurable_fun_sum _ ?_
  intro a _
  exact (aestronglyMeasurable_const.mul (F.meas (n + 3) a.1 a.2)).smul aestronglyMeasurable_const

theorem measurable : AEStronglyMeasurable (C.magnitude F) μ := by
  have ha : AEStronglyMeasurable (C.halfValue F) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      (F.meas 1 a.1 a.2).smul aestronglyMeasurable_const
  have hb : AEStronglyMeasurable (C.oneValue F) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      (F.meas 2 a.1 a.2).smul aestronglyMeasurable_const
  exact ((ha.add hb).add (C.tail_meas F)).norm

variable [IsProbabilityMeasure μ]

/-- Use physical masses m for all matrix estimates. The auxiliary sequence
b carries the same energies through the exponential-weight interface. -/
def supply (W : SpinWeights w c) (hc : c ≤ 1) (hp : 0 < p)
    (hn : ∀ k, 0 ≤ m k) (hs : Summable (fun n => w n * m (n + 3)))
    (b : ℕ → ℝ) (h1 : b 1 = m 1) (h2 : b 2 = m 2)
    (he : ∀ n, grossWeight (sGross p) (n + 3) * b (n + 3) = w n * m (n + 3)) :
    PositiveModes μ p (sGross p) b (C.magnitude F) := by
  have ht : ∀ᵐ ω ∂μ, 0 ≤ ‖C.tail F ω‖ := Filter.Eventually.of_forall fun _ => norm_nonneg _
  obtain ⟨hi, hB⟩ := W.of_modes hp hn hs ht (C.tail_meas F).norm (C.highValue F)
    (Filter.Eventually.of_forall (C.highValue_le F)) (Filter.Eventually.of_forall fun _ => le_rfl)
  refine {
    half := fun ω => ‖C.halfValue F ω‖
    one := fun ω => ‖C.oneValue F ω‖
    tail := fun ω => ‖C.tail F ω‖
    half_moments := by rw [h1]; exact F.half.half C.half C.half_mass
    one_moments := by rw [h2]; exact F.one.one C.one C.one_mass
    tail_nonneg := ht
    tail_integrable := hi
    hypercontractive := ?_
    nonneg := Filter.Eventually.of_forall fun _ => norm_nonneg _
    meas := C.measurable F
    dom := Filter.Eventually.of_forall fun _ =>
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) }
  rw [tsum_congr he]
  exact hB.trans (mul_le_of_le_one_left (tsum_nonneg fun n => mul_nonneg (W.nonneg n) (hn _)) hc)

/-- Original exponential supply from a single convergent weighted tail.
No bounds on moments of the tested array are assumed. -/
def positiveModes (hp : 3 ≤ p) (hn : ∀ k, 0 ≤ m k)
    (hs : Summable (fun n => grossWeight (sGross p) (n + 3) * m (n + 3))) :
    PositiveModes μ p (sGross p) m (C.magnitude F) :=
  C.supply F (grossTailWeights hp) (by norm_num) (by linarith) hn hs m rfl rfl (fun _ => rfl)

end SpinCoefficients

end

end R35
