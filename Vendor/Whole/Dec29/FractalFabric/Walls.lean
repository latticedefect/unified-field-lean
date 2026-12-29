import Vendor.Whole.Dec29.FractalFabric.Means

/-!
# Partition functions of walls are largest where nothing is turned

From `Means.means_le` to weights: any weight that is a power series in the half trace with coefficients `≥ 0`, Wilson's `e^{β t}` at every `β ≥ 0` among them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OffSheet

open MeasureTheory StatementsV3 Finset RH.SharedLink
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The means of `F` against walls are held by those of `F₁` against the same walls not turned. -/
structure Dom (F F₁ : (V → SUN 2) → ℝ) : Prop where
  cont : Continuous F
  cont₁ : Continuous F₁
  le : ∀ l : List (Wall V), (∀ w ∈ l, Rot w.M) → |∫ φ, F φ * (l.map fun w => val w φ).prod ∂HV V| ≤ ∫ φ, F₁ φ * (l.map fun w => val (flat w) φ).prod ∂HV V

theorem dom_one : Dom (fun _ : V → SUN 2 => 1) fun _ => 1 := by
  refine ⟨continuous_const, continuous_const, fun l hl => ?_⟩
  have h := means_le (ι := Fin l.length) _ univ (fun i => l[i.1]) rfl fun i => hl _ (List.getElem_mem _)
  have e : ∀ (g : Wall V → Wall V) (φ : V → SUN 2), (l.map fun w => val (g w) φ).prod = ∏ i : Fin l.length, val (g l[i.1]) φ := fun g φ => (Fin.prod_univ_fun_getElem l fun w => val (g w) φ).symm
  simp only [one_mul]
  rw [show (fun φ : V → SUN 2 => (l.map fun w => val w φ).prod) = fun φ => ∏ i : Fin l.length, val l[i.1] φ from funext (e id), show (fun φ : V → SUN 2 => (l.map fun w => val (flat w) φ).prod) = fun φ => ∏ i : Fin l.length, val (flat l[i.1]) φ from funext (e flat)]
  exact h

/-- A weight that is a power series in the half trace with coefficients `≥ 0`. -/
structure Good (W : ℝ → ℝ) where
  a : ℕ → ℝ
  nonneg : ∀ m, 0 ≤ a m
  sum : Summable a
  eq : ∀ t : ℝ, |t| ≤ 1 → HasSum (fun m => a m * t ^ m) (W t)
  cont : Continuous W

/-- **Wilson's weight is one**, at every `β ≥ 0`. -/
def wilson {β : ℝ} (hβ : 0 ≤ β) : Good fun t => Real.exp (β * t) where
  a m := β ^ m / (m.factorial : ℝ)
  nonneg m := by positivity
  sum := (NormedSpace.expSeries_div_hasSum_exp β).summable
  eq t _ := by
    have h := NormedSpace.expSeries_div_hasSum_exp (β * t)
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.congr_fun fun m => ?_
    rw [mul_pow]; ring
  cont := by fun_prop

lemma continuous_list (l : List (Wall V)) (g : Wall V → Wall V) : Continuous fun φ => (l.map fun w => val (g w) φ).prod := by
  induction l with
  | nil => simpa using continuous_const
  | cons w l ih => simp only [List.map_cons, List.prod_cons]; exact (continuous_val (g w)).mul ih

/-- One more wall under the weight `W`, term by term. -/
lemma series {W : ℝ → ℝ} (hW : Good W) {g : Wall V} (hg : Rot g.M) {F : (V → SUN 2) → ℝ} (hF : Continuous F) :
    HasSum (fun m => hW.a m * ∫ φ, F φ * val g φ ^ m ∂HV V) (∫ φ, F φ * W (val g φ) ∂HV V) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have c : ∀ m, Continuous fun φ => hW.a m * (F φ * val g φ ^ m) := fun m => continuous_const.mul (hF.mul ((continuous_val g).pow m))
  have b : ∀ m φ, ‖hW.a m * (F φ * val g φ ^ m)‖ ≤ hW.a m * C := fun m φ => by
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs (hW.a m), abs_of_nonneg (hW.nonneg m)]
    refine mul_le_mul_of_nonneg_left ?_ (hW.nonneg m)
    calc ‖F φ‖ * ‖val g φ‖ ^ m ≤ ‖F φ‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (val_le hg φ)) (norm_nonneg _)
      _ ≤ C := by rw [mul_one]; exact hC φ (Set.mem_univ _)
  have h := hasSum_integral_of_summable_integral_norm (μ := HV V) (F := fun m φ => hW.a m * (F φ * val g φ ^ m)) (fun m => int_cont (c m))
    (Summable.of_nonneg_of_le (fun m => integral_nonneg fun φ => norm_nonneg _) (fun m => by
      have h1 := integral_mono (μ := HV V) (int_cont (c m).norm) (int_cont continuous_const) (b m)
      simpa using h1) (hW.sum.mul_right C))
  simp only [integral_const_mul] at h
  have e : ∫ φ, ∑' m, hW.a m * (F φ * val g φ ^ m) ∂HV V = ∫ φ, F φ * W (val g φ) ∂HV V := by
    congr 1; funext φ
    have h1 := (hW.eq _ (val_le hg φ)).mul_left (F φ)
    rw [← h1.tsum_eq]; exact tsum_congr fun m => by ring
  rwa [e] at h

/-- One more wall under a good weight. -/
theorem dom_weight {F F₁ : (V → SUN 2) → ℝ} (h : Dom F F₁) {W : ℝ → ℝ} (hW : Good W) {g : Wall V} (hg : Rot g.M) :
    Dom (fun φ => F φ * W (val g φ)) fun φ => F₁ φ * W (val (flat g) φ) := by
  refine ⟨h.cont.mul (hW.cont.comp (continuous_val _)), h.cont₁.mul (hW.cont.comp (continuous_val _)), fun l hl => ?_⟩
  have s := series hW hg (F := fun φ => F φ * (l.map fun w => val w φ).prod) (h.cont.mul (continuous_list l id))
  have s₁ := series hW (g := flat g) rot_one (F := fun φ => F₁ φ * (l.map fun w => val (flat w) φ).prod) (h.cont₁.mul (continuous_list l flat))
  have e : ∀ (H K : (V → SUN 2) → ℝ) (P : (V → SUN 2) → ℝ), ∫ φ, H φ * K φ * P φ ∂HV V = ∫ φ, H φ * P φ * K φ ∂HV V := fun H K P => by congr 1; funext φ; ring
  rw [e F (fun φ => W (val g φ)), e F₁ (fun φ => W (val (flat g) φ)), ← s.tsum_eq, ← s₁.tsum_eq]
  have t : ∀ m, ‖hW.a m * ∫ φ, F φ * (l.map fun w => val w φ).prod * val g φ ^ m ∂HV V‖ ≤ hW.a m * ∫ φ, F₁ φ * (l.map fun w => val (flat w) φ).prod * val (flat g) φ ^ m ∂HV V := fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW.nonneg m)]
    refine mul_le_mul_of_nonneg_left ?_ (hW.nonneg m)
    have h1 := h.le (l ++ List.replicate m g) fun w hw => by
      rcases List.mem_append.1 hw with h2 | h2
      · exact hl w h2
      · rw [List.eq_of_mem_replicate h2]; exact hg
    simpa [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, mul_assoc] using h1
  exact tsum_of_norm_bounded s₁.summable.hasSum t

/-- **Walls are heaviest where nothing is turned**: on any finite graph, for any good weights, for every turn. -/
theorem walls_le {κ : Type*} (S : Finset κ) (g : κ → Wall V) (hg : ∀ i, Rot (g i).M) {W : κ → ℝ → ℝ} (hW : ∀ i, Good (W i)) :
    ∫ φ, ∏ i ∈ S, W i (val (g i) φ) ∂HV V ≤ ∫ φ, ∏ i ∈ S, W i (val (flat (g i)) φ) ∂HV V := by
  classical
  have h : Dom (fun φ => ∏ i ∈ S, W i (val (g i) φ)) fun φ => ∏ i ∈ S, W i (val (flat (g i)) φ) := by
    induction S using Finset.induction_on with
    | empty => simpa using dom_one
    | insert i S hi ih =>
      have h1 := dom_weight ih (hW i) (hg i)
      have e : ∀ f : κ → (V → SUN 2) → ℝ, (fun φ => ∏ j ∈ insert i S, f j φ) = fun φ => (∏ j ∈ S, f j φ) * f i φ := fun f => by funext φ; rw [prod_insert hi, mul_comm]
      rw [e fun j φ => W j (val (g j) φ), e fun j φ => W j (val (flat (g j)) φ)]
      exact h1
  have h2 := h.le [] (by simp)
  simp only [List.map_nil, List.prod_nil, mul_one] at h2
  exact (le_abs_self _).trans h2

end RH.OffSheet

end
