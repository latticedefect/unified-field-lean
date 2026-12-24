import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossThreshold
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossWilson

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

private theorem ordered_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (A : Fin n → Y →L[ℝ] Y) (h : ∀ i, ‖A i‖ ≤ (2:ℝ)/5) :
    ‖(List.ofFn A).prod‖ ≤ ((2:ℝ)/5)^n := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, pow_zero]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact le_rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h _) (ih (fun i => A i.succ) (fun i => h i.succ))
        (norm_nonneg _) (by norm_num))

variable {X Ω : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [TopologicalSpace Ω]
  {n : ℕ} (P : Fin n → Pattern) (d : Fin n → ℕ)
  (Z : Fin n → C(Ω × X × X, E → G))

def choices : Finset (Fin n → Finset E) := Fintype.piFinset (fun i => (P i).masks)

/-- Ordered operator composition with each mask factor and each D_ST
normalization included. The last index acts on the input first. -/
def path (β α : ℝ) (s : Fin n → Finset E) (U : Ω) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (List.ofFn fun i => (fac (s i).card / dst (d i)) • T μ μ β α (P i) (s i) (Z i) U).prod

def pathMass (β α p : ℝ) (U : Ω) : ℝ :=
  ∑ s ∈ choices P, ‖path μ P d Z β α s U‖ ^ p

theorem continuous_path (β α : ℝ) (s : Fin n → Finset E) :
    Continuous (path μ P d Z β α s) := by
  unfold path
  simp_rw [List.ofFn_eq_map]
  exact continuous_list_prod (f := fun i U =>
    (fac (s i).card / dst (d i)) • T μ μ β α (P i) (s i) (Z i) U) _
    (fun i _ => (show Continuous (fun _ : Ω => fac (s i).card / dst (d i)) from continuous_const).smul (T_continuous μ μ β α (P i) (s i) (Z i)))

theorem choices_le : (choices P).card ≤ 4^n := by
  rw [choices, Fintype.card_piFinset]
  calc
    _ ≤ ∏ _ : Fin n, 4 := Finset.prod_le_prod' (fun i _ => at_most_four (P i))
    _ = 4 ^ n := by simp

variable {β α p : ℝ}

theorem path_le (hd : ∀ i, 6 ≤ d i)
    (h : ∀ i, Bounded β α (P i) (fun _ => 1/40)) {s : Fin n → Finset E}
    (hs : s ∈ choices P) (U : Ω) :
    ‖path μ P d Z β α s U‖ ≤ ((2:ℝ)/5)^n := by
  apply ordered_le
  intro i
  have hi := T_le μ μ (Z i) (h i) (Fintype.mem_piFinset.mp hs i) U
  obtain ⟨h0, h1⟩ := fac_bounds (s i).card
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (dst_pos (hd i)).le),
    div_mul_eq_mul_div, div_le_iff₀ (dst_pos (hd i))]
  apply (mul_le_of_le_one_left (norm_nonneg _) h1).trans
  exact hi.trans (by linarith only [dst_lower (hd i)])

private theorem four_paths (hp : p = 3 ∨ p = 4) (n : ℕ) :
    (4 : ℝ)^n * (((2:ℝ)/5)^n) ^ p ≤ (((16:ℝ)/25)^n) ^ p := by
  have he (x : ℝ) (hx : 0 ≤ x) : (x^n)^p = (x^p)^n := by
    rw [← Real.rpow_natCast_mul hx, mul_comm (n:ℝ), Real.rpow_mul_natCast hx]
  rw [he _ (by norm_num), he _ (by norm_num), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rcases hp with rfl | rfl
  · norm_num [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  · norm_num [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem pathMass_le (hd : ∀ i, 6 ≤ d i)
    (h : ∀ i, Bounded β α (P i) (fun _ => 1/40)) (hp : p = 3 ∨ p = 4) (U : Ω) :
    pathMass μ P d Z β α p U ≤ (((16:ℝ)/25)^n) ^ p := by
  calc
    _ ≤ ∑ _s ∈ choices P, (((2:ℝ)/5)^n) ^ p :=
      Finset.sum_le_sum fun s hs => Real.rpow_le_rpow (norm_nonneg _)
        (path_le μ P d Z hd h hs U) (exponent_pos hp).le
    _ ≤ (4:ℝ)^n * (((2:ℝ)/5)^n) ^ p := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast choices_le P) (by positivity)
    _ ≤ _ := four_paths hp n

end R35.Cross
