import Vendor.Whole.Dec31.ThermalFlow.Levels
import Vendor.Whole.Dec31.MeetIntegers.Dense
import Vendor.Whole.Jan01.ThesisCh11.Bell
import Vendor.Whole.Jan01.ShrinkingPair.CountsPairs
import Vendor.Whole.Jan02.NightQuantum.NoSignalling
import Vendor.Whole.Jan02.NightQuantum.WarmIdeals
import Theorems.Thm_RH_LineCount_xi_hardySeq
import Theorems.Thm_RH_LineCount_hardySeq_strictMono

/-!
# Two cells that share one state, each warm by itself: the state is there exactly when the gas can be warm

**Tom's idea** (thesis, chapter 11; derivation chain §4.2.8): entanglement is two cells sharing one state.

Take a list of energies `E`, one for each level, and two copies of it, the near and the far. Let both be in the same level `a`, with the amplitude `e^{−βE_a/2}`. This is `joined E β`.

* **`exists_iff_warm`**: the sum of its squares is finite exactly if the partition function of `E` at `β` is. So the joined pair is a state exactly where the gas can be warm. **`exists_iff_balance`**: and that is exactly where a state in heat balance with the clock exists (`RH.ThermalFlow.exists_kms_iff`).
* **`each_side`**, `far_side`: one side alone has the weight `e^{−βE_a}` in the level `a` and no coherence between levels. **`near_mean`**: so the mean of every near observable is its mean in the thermal state `therm`. The pair has no heat, it is one pure state; each half is warm.
* **`kept`**: it does not change when the near clock runs forward and the far one back.
* `at_no_coldness`: for two levels and `β = 0` it is chapter 11's pair `|00⟩ + |11⟩` (`RH.ThesisCh11.Bell.vecI`).

**Where it is there.** `numbers`: for the energies `log n` exactly if `β > 1`. `ideals`: the same for the ideals of every number field (`RH.NightQuantum.WarmIdeals.warm_iff`). `gravity`: for the levels of the quantum lattice of gravity at every `β > 0`.

**Where it is not.** **`mirror_never_warm`**: if a map that is one to one takes each energy to its negative, and there are infinitely many levels, the gas is warm at no `β`. **`zeros_never_warm`**: so the heights of the zeros of `ζ`, which the mirror `ρ ↦ 1 − ρ` turns round, have no warm state and no joined pair, at any `β`. That there are infinitely many is Hardy's theorem (`RH.LineCount.xi_hardySeq`).

**Beside the pairs at a horizon.** `RH.GravityLaw.Bogoliubov.mean_number` and `RH.ShrinkingPair.CountsPairs.mix_mean` count what comes out at an edge: two kinds of quanta mixed with the amplitudes `A`, `B`, `|A|² − |B|² = 1`, and `|B|²` of them when nothing is sent. They have the number and not the state that is shared. **`one_mode`**: for the levels `0, w, 2w, …` of one kind of quantum and `e^{−βw} = |B|²/|A|²`, the near side of the joined pair holds `|B|²` quanta in the mean: the number of `mix_mean`.

**What it is not.** A statement that the two sides of a hole are in this state. Only the two numbers are compared.

**What it teaches.** Warmth need not be a lack of knowledge about the whole. It is what one half of a pair looks like by itself, and the pair exists under the same condition as the warmth.

**Triviality check.** This is the textbooks' thermofield double. The square of `e^{−x/2}` is `e^{−x}`. New to the tree are the state and that its condition is the gas's own.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.JoinedPair

open Complex RH.ThermalFlow Filter
open scoped ComplexConjugate InnerProductSpace

section Pair

variable {ι : Type*} [DecidableEq ι] (E : ι → ℝ) (β : ℝ)

/-- **The joined pair**: both in the level `a`, with the amplitude `e^{−βE_a/2}`. -/
def joined (p : ι × ι) : ℂ := if p.1 = p.2 then ((Real.exp (-(β * E p.1) / 2) : ℝ) : ℂ) else 0

theorem joined_same (a : ι) : joined E β (a, a) = ((Real.exp (-(β * E a) / 2) : ℝ) : ℂ) := if_pos rfl

theorem joined_other {a b : ι} (h : a ≠ b) : joined E β (a, b) = 0 := if_neg h

theorem joined_swap (a b : ι) : joined E β (b, a) = joined E β (a, b) := by
  by_cases h : a = b
  · rw [h]
  · rw [joined_other E β h, joined_other E β (Ne.symm h)]

omit [DecidableEq ι] in
theorem half_half (a : ι) : Real.exp (-(β * E a) / 2) * Real.exp (-(β * E a) / 2) = wt E β a := by
  rw [← Real.exp_add, wt]; congr 1; ring

/-- **The joined pair is a state exactly where the gas can be warm.** -/
theorem exists_iff_warm : Memℓp (joined E β) 2 ↔ Summable (wt E β) := by
  rw [memℓp_gen_iff (by norm_num)]
  have hi : Function.Injective fun a : ι => (a, a) := fun a b h => (Prod.ext_iff.1 h).1
  rw [← hi.summable_iff]
  · have e : ((fun p => ‖joined E β p‖ ^ (2 : ENNReal).toReal) ∘ fun a : ι => (a, a)) = wt E β := funext fun a => by
      rw [Function.comp_apply, joined_same, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.toReal_ofNat, Real.rpow_two, sq, half_half]
    rw [e]
  · rintro ⟨a, b⟩ h
    have hab : a ≠ b := fun e => h ⟨a, by rw [e]⟩
    rw [joined_other E β hab, norm_zero, ENNReal.toReal_ofNat]
    norm_num

/-- **One side alone**: the thermal weight in each level and nothing between two levels. -/
theorem each_side (a a' : ι) : ∑' b, joined E β (a, b) * conj (joined E β (a', b)) = if a = a' then ((wt E β a : ℝ) : ℂ) else 0 := by
  rw [tsum_eq_single a fun b hb => by rw [joined_other E β hb.symm, zero_mul]]
  split_ifs with h
  · subst h
    rw [joined_same, Complex.conj_ofReal, ← Complex.ofReal_mul, half_half]
  · rw [joined_other E β (Ne.symm h), map_zero, mul_zero]

/-- The far side is the same. -/
theorem far_side (b b' : ι) : ∑' a, joined E β (a, b) * conj (joined E β (a, b')) = if b = b' then ((wt E β b : ℝ) : ℂ) else 0 := by
  rw [← each_side]; exact tsum_congr fun a => by rw [joined_swap E β b a, joined_swap E β b' a]

/-- **Kept in time**: the near clock forward and the far clock back. -/
theorem kept (t : ℝ) (p : ι × ι) : exp (-(I * t * E p.1)) * exp (I * t * E p.2) * joined E β p = joined E β p := by
  by_cases h : p.1 = p.2
  · rw [h, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  · rw [joined, if_neg h, mul_zero]

/-- On finitely many levels: what is seen at the near side is the thermal matrix. -/
theorem near_joined [Fintype ι] : NoSignalling.near (fun p q => joined E β p * conj (joined E β q)) = Matrix.diagonal fun a => ((wt E β a : ℝ) : ℂ) := by
  ext a a'
  have h := each_side E β a a'
  rw [tsum_fintype] at h
  rw [Matrix.diagonal_apply]
  exact h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The mean of every near observable is its mean in the thermal state.** -/
theorem near_mean (e : HilbertBasis ι ℂ H) (hZ : Summable (wt E β)) (x : H →L[ℂ] H) :
    (∑' a, ∑' a', (∑' b, joined E β (a, b) * conj (joined E β (a', b))) * ⟪e a', x (e a)⟫_ℂ) / part E β = therm e E β hZ x := by
  rw [therm_apply]
  congr 1
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single a fun a' h => by rw [each_side, if_neg h.symm, zero_mul], each_side, if_pos rfl]

/-- **The joined pair exists exactly where heat balance does.** -/
theorem exists_iff_balance [Nonempty ι] {e : HilbertBasis ι ℂ H} {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : Clock e E U) (hβ : 0 < β) :
    Memℓp (joined E β) 2 ↔ ∃ φ, NState e φ ∧ Kms U β φ := by
  rw [exists_iff_warm, exists_kms_iff hU hβ]

end Pair

/-- With no coldness at all two levels make chapter 11's pair. -/
theorem at_no_coldness (E : Fin 2 → ℝ) (p : Fin 2 × Fin 2) : joined E 0 p = RH.ThesisCh11.Bell.vecI p := by
  rw [joined, RH.ThesisCh11.Bell.vecI]; simp

/-! ## Where it is there -/

/-- **The numbers**: energies `log n`. -/
theorem numbers (β : ℝ) : Memℓp (joined logE β) 2 ↔ 1 < β := by rw [exists_iff_warm, wt_logE]; exact RH.BostConnes.bcZ_summable_iff β

open Classical in
/-- **The ideals of every number field.** -/
theorem ideals (K : Type) [Field K] [NumberField K] (β : ℝ) : Memℓp (joined (WarmIdeals.energy K) β) 2 ↔ 1 < β := by
  rw [exists_iff_warm]; exact WarmIdeals.warm_iff β

open RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root in
/-- **The quantum lattice of gravity**, at every coupling and every `β > 0`. -/
theorem gravity {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {β : ℝ} (hβ : 0 < β) : Memℓp (joined (levN T n ε) β) 2 :=
  (exists_iff_warm _ _).2 ((levels_lattice T n hε).summable β hβ)

/-! ## Where it is not -/

/-- **A gas with infinitely many levels that a mirror turns round is never warm.** -/
theorem mirror_never_warm {ι : Type*} [Infinite ι] {E : ι → ℝ} {σ : ι → ι} (hi : Function.Injective σ) (hE : ∀ i, E (σ i) = -E i) (β : ℝ) : ¬Summable (wt E β) := by
  intro h
  have s := h.add (h.comp_injective hi)
  have two : ∀ i, 1 ≤ wt E β i + (wt E β ∘ σ) i := fun i => by
    rw [Function.comp_apply, wt, wt, hE]
    rcases le_total 0 (β * E i) with h0 | h0
    · have : 1 ≤ Real.exp (-(β * -E i)) := Real.one_le_exp (by linarith)
      linarith [Real.exp_pos (-(β * E i))]
    · have : 1 ≤ Real.exp (-(β * E i)) := Real.one_le_exp (by linarith)
      linarith [Real.exp_pos (-(β * -E i))]
  have z := s.tendsto_cofinite_zero
  have c : ∀ᶠ i in cofinite, wt E β i + (wt E β ∘ σ) i < 1 := z.eventually_lt_const one_pos
  obtain ⟨i, hi'⟩ := c.exists
  exact absurd (two i) (not_le.2 hi')

/-- There are infinitely many zeros: Hardy's. -/
instance zeros_infinite : Infinite RH.MeetIntegers.Z :=
  Infinite.of_injective (fun n : ℕ => (⟨_, RH.LineCount.xi_hardySeq n⟩ : RH.MeetIntegers.Z)) fun m n h => by
    have h1 := congrArg (fun z : RH.MeetIntegers.Z => z.val.im) h
    simp at h1
    exact RH.LineCount.hardySeq_strictMono.injective h1

open Classical in
/-- **The heights of the zeros of `ζ` are warm at no `β`**, and no two copies of them can be joined. -/
theorem zeros_never_warm (β : ℝ) : ¬Summable (wt RH.MeetIntegers.ord β) ∧ ¬Memℓp (joined RH.MeetIntegers.ord β) 2 := by
  have h := mirror_never_warm (E := RH.MeetIntegers.ord) (σ := RH.SorryFill.TowerLimitClosed.reflect)
    (fun a b h => by rw [← RH.SorryFill.TowerLimitClosed.reflect_reflect a, h, RH.SorryFill.TowerLimitClosed.reflect_reflect]) RH.MeetIntegers.ord_reflect β
  exact ⟨h, fun k => h ((exists_iff_warm _ _).1 k)⟩

/-! ## One kind of quantum -/

/-- **The near side of one mode holds `|B|²` quanta**, as many as come out of an edge with the amplitudes `A`, `B`. -/
theorem one_mode {A B : ℂ} (hAB : ‖A‖ ^ 2 - ‖B‖ ^ 2 = 1) {β w : ℝ} (hw : Real.exp (-(β * w)) = ‖B‖ ^ 2 / ‖A‖ ^ 2) :
    (((∑' n : ℕ, n * wt (fun n : ℕ => n * w) β n) / part (fun n : ℕ => n * w) β : ℝ) : ℂ) =
      RH.ShrinkingPair.CountsPairs.mean (RH.ShrinkingPair.CountsPairs.mix' A B * RH.ShrinkingPair.CountsPairs.mix A B) := by
  have hA : 0 < ‖A‖ ^ 2 := by nlinarith [sq_nonneg ‖B‖]
  have e : ∀ n : ℕ, wt (fun n : ℕ => n * w) β n = (‖B‖ ^ 2 / ‖A‖ ^ 2) ^ n := fun n => by
    rw [← hw, wt, ← Real.exp_nat_mul]; congr 1; ring
  have x0 : 0 ≤ ‖B‖ ^ 2 / ‖A‖ ^ 2 := by positivity
  have x1 : ‖B‖ ^ 2 / ‖A‖ ^ 2 < 1 := (div_lt_one hA).2 (by linarith)
  have n1 : ‖‖B‖ ^ 2 / ‖A‖ ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg x0]
  rw [RH.ShrinkingPair.CountsPairs.mix_mean, part]
  simp only [e]
  rw [tsum_coe_mul_geometric_of_norm_lt_one n1, tsum_geometric_of_lt_one x0 x1]
  congr 1
  have h1 : 1 - ‖B‖ ^ 2 / ‖A‖ ^ 2 = 1 / ‖A‖ ^ 2 := by rw [eq_div_iff hA.ne', sub_mul, div_mul_cancel₀ _ hA.ne', one_mul, hAB]
  rw [h1]
  have hn := hA.ne'
  generalize ‖A‖ ^ 2 = a at hn ⊢
  field_simp

end RH.NightQuantum.JoinedPair

#print axioms RH.NightQuantum.JoinedPair.exists_iff_warm
#print axioms RH.NightQuantum.JoinedPair.each_side
#print axioms RH.NightQuantum.JoinedPair.near_mean
#print axioms RH.NightQuantum.JoinedPair.exists_iff_balance
#print axioms RH.NightQuantum.JoinedPair.numbers
#print axioms RH.NightQuantum.JoinedPair.ideals
#print axioms RH.NightQuantum.JoinedPair.gravity
#print axioms RH.NightQuantum.JoinedPair.zeros_never_warm
#print axioms RH.NightQuantum.JoinedPair.one_mode
