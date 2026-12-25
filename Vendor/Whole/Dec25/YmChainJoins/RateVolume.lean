import Vendor.Whole.Dec25.YmChainJoins.FixedBox
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An explicit lower bound of the partition function at weak coupling

`FixedBox.siteZ_ge` gives `Z ≥ m e^{-ηβ}` with a constant `m > 0` that is not computed. Here the constant is computed, for every
group `SU(N)` and every finite set of sites.

* `ball_haar`: with `d` coordinates (`Unit'`), the elements with `2 plaq g ≤ d/m²` have Haar measure at least `(2m+1)^{-d}`.
  Proof: the unit vectors fall in `(2m+1)^d` cells of side `1/m`; one cell has at least the average measure; a translate of the
  ball contains it.
* **`siteZ_ge_explicit`**: `Z ≥ exp(-(d |X| (2 log β + 57)))` for `β ≥ 1`.

Used by name: `Unit'`, `len`, `len_mul_le` (`FixedBox`), `act4`, `siteZ` (`Vendor/Whole/Dec23/OneBox/BoxTorus.lean`). New: all
statements. For `SU(2)` a sharper power (`r³` in place of `r⁴`) is `RH.FixedBox.ball_ge`; it would change only the constant `2`
in front of `log β`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

noncomputable section

namespace RH.YmChainJoins

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox

variable {N : ℕ} {ι : Type} [Fintype ι] {v : ι → SUN N → ℝ}

/-- Twice the plaquette density is the squared distance of the unit vectors. -/
theorem two_plaq (hv : Unit' v) (g h : SUN N) : 2 * plaq N (g⁻¹ * h) = ∑ j, (v j g - v j h) ^ 2 := by
  have h1 := hv.inner g h
  have h2 := hv.self g
  have h3 := hv.self h
  have e : ∑ j, (v j g - v j h) ^ 2 = ∑ j, v j g * v j g - 2 * ∑ j, v j g * v j h + ∑ j, v j h * v j h := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, h2, h3, ← h1]; ring

theorem coord_abs_le (hv : Unit' v) (g : SUN N) (j : ι) : |v j g| ≤ 1 := by
  have h1 : v j g * v j g ≤ 1 := by
    rw [← hv.self g]
    exact Finset.single_le_sum (f := fun j => v j g * v j g) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  exact abs_le_one_iff_mul_self_le_one.2 h1

/-- **A ball of radius `√d/m` has Haar measure at least `(2m+1)^{-d}`.** -/
theorem ball_haar (hv : Unit' v) {m : ℕ} (hm : 0 < m) :
    ((2 * m + 1 : ℝ) ^ Fintype.card ι)⁻¹ ≤ (sunHaar N).real {g | 2 * plaq N g ≤ Fintype.card ι / (m : ℝ) ^ 2} := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set S : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m with hS
  have hcard : (S.card : ℝ) = (2 * m + 1 : ℝ) ^ Fintype.card ι := by
    rw [hS, Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ]
    have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [this]; push_cast; ring
  set C : (ι → ℤ) → Set (SUN N) := fun c => {g | ∀ j, ⌊(m : ℝ) * v j g⌋ = c j} with hC
  have hcov : (Set.univ : Set (SUN N)) ⊆ ⋃ c ∈ S, C c := fun g _ => by
    refine Set.mem_biUnion (x := fun j => ⌊(m : ℝ) * v j g⌋) ?_ (fun j => rfl)
    rw [Finset.mem_coe, hS, Fintype.mem_piFinset]
    intro j
    have h1 := abs_le.1 (coord_abs_le hv g j)
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; nlinarith
    · have : (⌊(m : ℝ) * v j g⌋ : ℝ) ≤ m := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast this
  have h1 : (1 : ℝ) ≤ ∑ c ∈ S, (sunHaar N).real (C c) := by
    calc (1 : ℝ) = (sunHaar N).real Set.univ := probReal_univ.symm
      _ ≤ (sunHaar N).real (⋃ c ∈ S, C c) := measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ _ := measureReal_biUnion_finset_le _ _
  have hpos : (0 : ℝ) < (2 * m + 1 : ℝ) ^ Fintype.card ι := by positivity
  obtain ⟨c, -, hc⟩ : ∃ c ∈ S, ((2 * m + 1 : ℝ) ^ Fintype.card ι)⁻¹ ≤ (sunHaar N).real (C c) := by
    by_contra hcon
    push Not at hcon
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; exact_mod_cast (hcard ▸ hpos : (0 : ℝ) < S.card)
    have h2 := Finset.sum_lt_sum_of_nonempty hne hcon
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hpos.ne'] at h2
    linarith
  obtain ⟨g, hg⟩ : (C c).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty.1 hcon, measureReal_empty] at hc
    exact absurd hc (not_le.2 (inv_pos.2 hpos))
  refine hc.trans ?_
  have hBm : MeasurableSet {h : SUN N | 2 * plaq N h ≤ Fintype.card ι / (m : ℝ) ^ 2} :=
    (isClosed_le (continuous_const.mul (continuous_plaq N)) continuous_const).measurableSet
  have e : (sunHaar N).real {h : SUN N | 2 * plaq N h ≤ Fintype.card ι / (m : ℝ) ^ 2} =
      (sunHaar N).real ((fun h => g⁻¹ * h) ⁻¹' {h : SUN N | 2 * plaq N h ≤ Fintype.card ι / (m : ℝ) ^ 2}) := by
    rw [measureReal_def, measureReal_def, (measurePreserving_mul_left (sunHaar N) g⁻¹).measure_preimage hBm.nullMeasurableSet]
  rw [e]
  refine measureReal_mono fun h hh => ?_
  show 2 * plaq N (g⁻¹ * h) ≤ _
  rw [two_plaq hv, le_div_iff₀ (by positivity), Finset.sum_mul]
  calc ∑ j, (v j g - v j h) ^ 2 * (m : ℝ) ^ 2 ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        have h3 := Int.abs_sub_lt_one_of_floor_eq_floor ((hg j).trans (hh j).symm)
        rw [← mul_sub] at h3
        have h4 := (sq_lt_one_iff_abs_lt_one _).2 h3
        rw [mul_pow] at h4
        linarith
    _ = _ := by simp

theorem len_nonneg (g : SUN N) : 0 ≤ len N g := Real.sqrt_nonneg _

theorem len_sq (g : SUN N) : len N g ^ 2 = 2 * plaq N g := Real.sq_sqrt (mul_nonneg zero_le_two (plaq_nonneg N g))

theorem len_inv (g : SUN N) : len N g⁻¹ = len N g := by rw [len, len, plaq_inv]

/-- Links of length at most `r` give an action of at most `48 r²` for each site. -/
theorem act4_le_of_len {X : Type} [Fintype X] (sh : Fin 4 → X → X) (hv : Unit' v) {U : X → Fin 4 → SUN N} {r : ℝ}
    (h : ∀ x μ, len N (U x μ) ≤ r) : act4 sh U ≤ 48 * Fintype.card X * r ^ 2 := by
  have hp : ∀ x μ ν, plaq N (plaq4 sh U x μ ν) ≤ 8 * r ^ 2 := fun x μ ν => by
    have h1 : len N (plaq4 sh U x μ ν) ≤ 4 * r := by
      unfold plaq4
      have a1 := len_mul_le hv (U x μ * U (sh μ x) ν * (U (sh ν x) μ)⁻¹) (U x ν)⁻¹
      have a2 := len_mul_le hv (U x μ * U (sh μ x) ν) (U (sh ν x) μ)⁻¹
      have a3 := len_mul_le hv (U x μ) (U (sh μ x) ν)
      rw [len_inv] at a1 a2
      linarith [h x μ, h (sh μ x) ν, h (sh ν x) μ, h x ν]
    have h2 := pow_le_pow_left₀ (len_nonneg _) h1 2
    rw [len_sq] at h2
    linarith
  have h1 : ∀ x : X, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq N (plaq4 sh U x μ ν) ≤
      48 * r ^ 2 := fun x => by
    calc _ ≤ ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), 8 * r ^ 2 :=
          Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hp x μ ν
      _ = 48 * r ^ 2 := by
          simp only [Finset.sum_filter, Fin.sum_univ_four]
          norm_num [Fin.lt_def]
          ring
  calc act4 sh U ≤ ∑ _x : X, 48 * r ^ 2 := Finset.sum_le_sum fun x _ => h1 x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The partition function against one scale `1/m` of the links. -/
theorem siteZ_ge_scale {X : Type} [Fintype X] (sh : Fin 4 → X → X) (hv : Unit' v) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : 0 < m) : (((2 * m + 1 : ℝ) ^ Fintype.card ι)⁻¹) ^ (4 * Fintype.card X) *
      Real.exp (-(β * (48 * Fintype.card X * (Fintype.card ι / (m : ℝ) ^ 2)))) ≤ siteZ N sh β := by
  set B : Set (SUN N) := {g | 2 * plaq N g ≤ Fintype.card ι / (m : ℝ) ^ 2} with hB
  have hBm : MeasurableSet B := (isClosed_le (continuous_const.mul (continuous_plaq N)) continuous_const).measurableSet
  set V : Set (X → Fin 4 → SUN N) := Set.univ.pi fun _ => Set.univ.pi fun _ => B with hV
  have hVm : MeasurableSet V := MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => hBm
  have hVv : (confM N X).real V = (sunHaar N).real B ^ (4 * Fintype.card X) := by
    rw [measureReal_def, hV, Measure.pi_pi]
    simp only [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, ENNReal.toReal_pow, measureReal_def]
  have hi : Integrable (fun U => Real.exp (-(β * act4 sh U))) (confM N X) :=
    cintF _ (Real.continuous_exp.comp (continuous_const.mul (continuous_act4 sh)).neg)
  have hr0 : (0 : ℝ) ≤ Fintype.card ι / (m : ℝ) ^ 2 := by positivity
  calc _ ≤ (confM N X).real V * Real.exp (-(β * (48 * Fintype.card X * (Fintype.card ι / (m : ℝ) ^ 2)))) := by
        rw [hVv]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (ball_haar hv hm) _) (Real.exp_pos _).le
    _ = ∫ _U in V, Real.exp (-(β * (48 * Fintype.card X * (Fintype.card ι / (m : ℝ) ^ 2)))) ∂confM N X := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ U in V, Real.exp (-(β * act4 sh U)) ∂confM N X := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hVm fun U hU => ?_
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ))
        have h1 := act4_le_of_len sh hv (U := U) (r := √(Fintype.card ι / (m : ℝ) ^ 2)) fun x μ =>
          Real.sqrt_le_sqrt (hU x (Set.mem_univ x) μ (Set.mem_univ μ))
        rwa [Real.sq_sqrt hr0] at h1
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun U => (Real.exp_pos _).le)

/-- **The partition function is at least `exp(-(d |X| (2 log β + 57)))`** for `β ≥ 1`. -/
theorem siteZ_ge_explicit {X : Type} [Fintype X] (sh : Fin 4 → X → X) (hv : Unit' v) {β : ℝ} (hβ : 1 ≤ β) :
    Real.exp (-(Fintype.card ι * Fintype.card X * (2 * Real.log β + 57))) ≤ siteZ N sh β := by
  have hβ0 : 0 < β := by linarith
  have hs1 : 1 ≤ √β := Real.one_le_sqrt.2 hβ
  have hsq : √β ^ 2 = β := Real.sq_sqrt hβ0.le
  set m := ⌈√β⌉₊ with hm
  have hm0 : 0 < m := Nat.ceil_pos.2 (by linarith)
  have hm1 : √β ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < √β + 1 := Nat.ceil_lt_add_one (by linarith)
  refine le_trans ?_ (siteZ_ge_scale sh hv hβ0.le hm0)
  set d : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hd
  set n : ℝ := ((Fintype.card X : ℕ) : ℝ) with hn
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hb : (0 : ℝ) < 2 * m + 1 := by positivity
  have e1 : (((2 * m + 1 : ℝ) ^ Fintype.card ι)⁻¹) ^ (4 * Fintype.card X) =
      Real.exp (-(d * n * (4 * Real.log (2 * m + 1)))) := by
    rw [inv_pow, ← pow_mul, Real.exp_neg]
    congr 1
    have h1 : d * n * (4 * Real.log (2 * m + 1)) =
        ((Fintype.card ι * (4 * Fintype.card X) : ℕ) : ℝ) * Real.log (2 * m + 1) := by
      push_cast; ring
    rw [h1, Real.exp_nat_mul, Real.exp_log hb]
  rw [e1, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : Real.log (2 * m + 1) ≤ 3 * Real.log 2 + Real.log β / 2 := by
    have h3 : (2 * m + 1 : ℝ) ≤ 8 * √β := by linarith
    have h4 := Real.log_le_log hb h3
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_sqrt hβ0.le, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h4
    exact_mod_cast h4
  have h5 := Real.log_two_lt_d9
  have h6 : β * (48 * n * (d / (m : ℝ) ^ 2)) ≤ d * n * 48 := by
    have h7 : β ≤ (m : ℝ) ^ 2 := by rw [← hsq]; exact pow_le_pow_left₀ (by linarith) hm1 2
    have hm' : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have e : β * (48 * n * (d / (m : ℝ) ^ 2)) = d * n * 48 * (β / (m : ℝ) ^ 2) := by ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hm').2 h7)
  have h8 := mul_le_mul_of_nonneg_left (show 4 * Real.log (2 * m + 1) ≤ 2 * Real.log β + 9 by linarith)
    (mul_nonneg hd0 hn0)
  linarith

end RH.YmChainJoins

#print axioms RH.YmChainJoins.ball_haar
#print axioms RH.YmChainJoins.siteZ_ge_explicit
