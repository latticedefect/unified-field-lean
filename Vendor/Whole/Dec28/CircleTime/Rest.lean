import Vendor.Whole.Dec28.CircleTime.LinearField
import Vendor.Whole.Dec28.CircleTime.Arcs

/-!
# Where distant fields commute, the field on the vacuum is at rest

The estimate at one number of points, `w = L/J` the width of `J` arcs, `h` a test function with `|h| ≤ B`, `f` a centred observable of slope `C` with fourth moment at most `M`.

* `l1_piece_le`: a piece of `h` has integral at most `3 B w`; `piece_move`: in the time `w` it moves by at most `3 B w ρ`, where
  `ρ² = η² (1 + M) + 16 d² + 3 C² G²/N` and `d` is what the state at **one point** has near the energy `1/w`.
* **`rest_lattice`**: `‖Φ(h) vac‖² − ⟪Φ(h) vac, e^{−tH} Φ(h) vac⟫ ≤ 5 t (63 B² L √(1 + M) ρ + F/w²) + 2 C² G² B² L w`, `F` the time integrals of the commutators of distant pieces. The `J` arcs
  have at most `7` neighbours each, each pair of neighbours gives `w² ρ`, and `J w = L`: one power of `w` is left, against the time `w`.
* **`rest_limit`**: along any lattices with couplings in `[c, G]` for which the commutators of distant pieces tend to `0`, the left side tends to `0` for every `t`: **the field on the vacuum is at rest**.
  The scales `w = L/(J₀ q^j)` share the state at one point (`sum_scales_le`), so at one of them `d` is small.

This is the argument of `notes/ManyPoints.verify.md` (second pass, items 3 to 6; third pass §5b) at a finite number of points, without the limit space and without its spectral measure.

Used by name: `piece`, `sum_piece`, `piece_apart`, `card_near_le`, `card_neighbours_le` (`Arcs.lean`), `fld`, `norm_fld_le`, `fld_energy`, `energy_l1`, `scale_fld_le`, `im_fld`
(`LinearField.lean`), `evo_real_sub_le`, `sum_scales_le`, `still_of_integral` (`Spectrum.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open MeasureTheory Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleBox

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L)

/-! ## 1. The integral of a piece -/

include hL in
theorem l1_le {n : ℕ} {h : Test L} {B : ℝ} (hB : ∀ x, |h.1 x| ≤ B) : l1 L n h ≤ B * L := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc l1 L n h ≤ ∑ _i : Fin (n + 1), L / (n + 1) * B := Finset.sum_le_sum fun i _ => by
        rw [wgt, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / ((n : ℝ) + 1))]
        exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
    _ = B * L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp

theorem l1_piece_le {J : ℕ} (hJ : 2 ≤ J) {n : ℕ} (hn : J ≤ n + 1) (j : Fin J) {h : Test L} {B : ℝ} (hB : ∀ x, |h.1 x| ≤ B) :
    l1 L n (piece hL hJ j h) ≤ 3 * B * (L / J) := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  set s := Finset.univ.filter fun i : Fin (n + 1) => circDist L ((i : ℕ) * (L / ((n + 1 : ℕ) : ℝ))) (node L J j) ≤ L / J with hs
  have hw : ∀ i, i ∉ s → wgt L n (piece hL hJ j h) i = 0 := fun i hi => by
    have h1 : (piece hL hJ j h).1 (i * (L / (n + 1))) = 0 := by
      by_contra hne
      refine hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩)
      push_cast
      exact (piece_supp hL hJ hne).le
    rw [wgt, h1, mul_zero]
  have hc := card_near_le hL (Nat.succ_pos n) (node L J j) (r := L / J) (by positivity) s fun i hi => (Finset.mem_filter.1 hi).2
  have hle : L / (n + 1) ≤ L / J := div_le_div_of_nonneg_left hL.le hJ0 (by exact_mod_cast hn)
  calc l1 L n (piece hL hJ j h) = ∑ i ∈ s, |wgt L n (piece hL hJ j h) i| :=
        (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hw i hi, abs_zero]).symm
    _ ≤ ∑ _i ∈ s, L / (n + 1) * B := Finset.sum_le_sum fun i _ => by
        rw [wgt, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / ((n : ℝ) + 1))]
        exact mul_le_mul_of_nonneg_left ((abs_piece_le hL hJ j h _).trans (hB _)) (by positivity)
    _ = s.card * (L / (n + 1) * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (L / J) * ((n + 1 : ℕ) : ℝ) / L + 1) * (L / (n + 1) * B) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = B * (2 * (L / J) + L / (n + 1)) := by push_cast; field_simp
    _ ≤ B * (2 * (L / J) + L / J) := by gcongr
    _ = _ := by ring

/-! ## 2. One number of points -/

variable (g : ℕ → ℝ)

/-- What the state at one point has near the energy `1/w`. -/
def dOne (L : ℝ) (n : ℕ) (f : Obs) (w η N : ℝ) : ℝ :=
  ‖evoN T L g n ((w / (4 * N) : ℝ) : ℂ) (ptv T g n f 0) - evoN T L g n ((4 * w / η : ℝ) : ℂ) (ptv T g n f 0)‖

/-- The square of the rate at which a piece moves. -/
def rhoSq (M C G d η N : ℝ) : ℝ := η ^ 2 * (1 + M) + 16 * d ^ 2 + 3 * C ^ 2 * G ^ 2 / N

section one

variable {T g} {n : ℕ} {f : Obs} {C G M : ℝ} (hC : Slope C f) (hM : ∀ i : Fin (n + 1), ∫ z, f.1 (z i) ^ 4 * ‖vN T g n z‖ ^ 2 ∂muN (n + 1) ≤ M)
  (h0 : 0 ≤ g n) (hG : g n ≤ G)
include hL hC hM h0 hG

/-- The energy of the field against the integral of the test function. -/
theorem fld_energy_le {h : Test L} {B : ℝ} (hB : ∀ x, |h.1 x| ≤ B) : EnergyLe (bN T g n) (enK T L g n) (fld T L g n f h) (2 * C ^ 2 * G ^ 2 * B * l1 L n h) := by
  refine (fld_energy T L g n f hM hC h).mono ((energy_l1 L g n hL h hB).trans ?_)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have := l1_nonneg L n h
  have := pow_le_pow_left₀ h0 hG 2
  gcongr

/-- **A piece moves little in the time of its own width.** -/
theorem piece_move {J : ℕ} (hJ : 2 ≤ J) (hn : J ≤ n + 1) (j : Fin J) {h : Test L} {B : ℝ} (hB : ∀ x, |h.1 x| ≤ B) {η N τ : ℝ} (hη : 0 < η) (hN : 0 < N) (hτ : |τ| ≤ L / J) :
    ‖evoN T L g n (-(τ : ℂ) * Complex.I) (fld T L g n f (piece hL hJ j h)) - fld T L g n f (piece hL hJ j h)‖ ≤
      3 * B * (L / J) * √(rhoSq M C G (dOne T g L n f (L / J) η N) η N) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 := M_nonneg hM
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hw : 0 < L / J := by positivity
  have hp := l1_piece_le hL hJ hn j hB
  have hp0 := l1_nonneg L n (piece hL hJ j h)
  have hpB : ∀ x, |(piece hL hJ j h).1 x| ≤ B := fun x => (abs_piece_le hL hJ j h x).trans (hB x)
  set d := dOne T g L n f (L / J) η N with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have key := evo_real_sub_le (bN T g n) (enK_nonneg T L g n) hw hη hN hτ (fld_energy_le hL hC hM h0 hG hpB)
  have a1 : ‖fld T L g n f (piece hL hJ j h)‖ ^ 2 ≤ (3 * B * (L / J)) ^ 2 * (1 + M) := by
    have := (norm_fld_le hM (piece hL hJ j h)).trans (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _))
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    rwa [mul_pow, Real.sq_sqrt (by linarith)] at this
  have a2 : ‖evoN T L g n ((L / J / (4 * N) : ℝ) : ℂ) (fld T L g n f (piece hL hJ j h)) - evoN T L g n ((4 * (L / J) / η : ℝ) : ℂ) (fld T L g n f (piece hL hJ j h))‖ ^ 2 ≤
      (3 * B * (L / J)) ^ 2 * d ^ 2 := by
    have k := scale_fld_le T L g n f ⟨L / J / (4 * N), by positivity⟩ ⟨4 * (L / J) / η, by positivity⟩ (piece hL hJ j h)
    have k2 := k.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) k2 2
  have a3 : 4 * (L / J) / N * (2 * C ^ 2 * G ^ 2 * B * l1 L n (piece hL hJ j h)) ≤ (3 * B * (L / J)) ^ 2 * (3 * C ^ 2 * G ^ 2 / N) := by
    calc 4 * (L / J) / N * (2 * C ^ 2 * G ^ 2 * B * l1 L n (piece hL hJ j h)) ≤ 4 * (L / J) / N * (2 * C ^ 2 * G ^ 2 * B * (3 * B * (L / J))) := by gcongr
      _ = (B * (L / J)) ^ 2 * (C ^ 2 * G ^ 2 / N) * 24 := by ring
      _ ≤ (B * (L / J)) ^ 2 * (C ^ 2 * G ^ 2 / N) * 27 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  have hr : 0 ≤ rhoSq M C G d η N := by unfold rhoSq; positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hr]
  refine key.trans ?_
  have b1 := mul_le_mul_of_nonneg_left a1 (sq_nonneg η)
  have b2 := mul_le_mul_of_nonneg_left a2 (by norm_num : (0 : ℝ) ≤ 16)
  have e : (3 * B * (L / J)) ^ 2 * rhoSq M C G d η N = η ^ 2 * ((3 * B * (L / J)) ^ 2 * (1 + M)) + 16 * ((3 * B * (L / J)) ^ 2 * d ^ 2) +
      (3 * B * (L / J)) ^ 2 * (3 * C ^ 2 * G ^ 2 / N) := by unfold rhoSq; ring
  rw [e]
  exact add_le_add (add_le_add b1 b2) a3

theorem continuous_im_fld (h k : Test L) : Continuous fun τ : ℝ => (⟪fld T L g n f h, evoN T L g n (-(τ : ℂ) * Complex.I) (fld T L g n f k)⟫_ℂ).im := by
  obtain ⟨B, -, hB⟩ := test_bound hL k
  have hE := fld_energy_le hL hC hM h0 hG hB
  set κ' := 2 * C ^ 2 * G ^ 2 * B * l1 L n k with hκ
  have hκ0 : 0 ≤ κ' := (hE ∅).trans' (by simp)
  have hc : Continuous fun τ : ℝ => evoN T L g n (-(τ : ℂ) * Complex.I) (fld T L g n f k) := by
    refine continuous_iff_continuousAt.2 fun τ => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ σ : ℝ, ‖evoN T L g n (-(σ : ℂ) * Complex.I) (fld T L g n f k) - evoN T L g n (-(τ : ℂ) * Complex.I) (fld T L g n f k)‖ ≤ √(2 * |σ - τ| * κ') := fun σ => by
      refine Real.le_sqrt_of_sq_le ?_
      have a := evo_sub_sq_le (bN T g n) (enK_nonneg T L g n) (ζ := -(σ : ℂ) * Complex.I) (ζ' := -(τ : ℂ) * Complex.I) (by simp) (by simp) hE
      have e : ‖-(σ : ℂ) * Complex.I - -(τ : ℂ) * Complex.I‖ = |σ - τ| := by
        rw [show -(σ : ℂ) * Complex.I - -(τ : ℂ) * Complex.I = -(((σ - τ : ℝ) : ℂ) * Complex.I) by push_cast; ring, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      rwa [e] at a
    refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
    have : Continuous fun σ : ℝ => √(2 * |σ - τ| * κ') := by fun_prop
    simpa using this.tendsto τ
  exact Complex.continuous_im.comp (continuous_const.inner hc)

open Classical in
/-- **The field on the vacuum is nearly at rest**, up to the commutators of distant pieces. -/
theorem rest_lattice {J : ℕ} (hJ : 2 ≤ J) (hn : J ≤ n + 1) {h : Test L} {B : ℝ} (hB : ∀ x, |h.1 x| ≤ B) {η N t F : ℝ} (hη : 0 < η) (hN : 0 < N) (ht : 0 ≤ t)
    (hF : ∑ j, ∑ l, (if 3 * (L / J) ≤ circDist L (node L J j) (node L J l) then
      |∫ τ in (0 : ℝ)..(L / J), (⟪fld T L g n f (piece hL hJ j h), evoN T L g n (-(τ : ℂ) * Complex.I) (fld T L g n f (piece hL hJ l h))⟫_ℂ).im| else 0) ≤ F) :
    ‖fld T L g n f h‖ ^ 2 - (⟪fld T L g n f h, evoN T L g n ((t : ℝ) : ℂ) (fld T L g n f h)⟫_ℂ).re ≤
      5 * t * (63 * B ^ 2 * L * √(1 + M) * √(rhoSq M C G (dOne T g L n f (L / J) η N) η N) + F / (L / J) ^ 2) + 2 * C ^ 2 * G ^ 2 * B ^ 2 * L * (L / J) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 := M_nonneg hM
  have hG0 : 0 ≤ G := h0.trans hG
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  set w := L / J with hw
  have hw0 : 0 < w := by positivity
  set ρ := √(rhoSq M C G (dOne T g L n f w η N) η N) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set a : Fin J → HN (n + 1) := fun j => fld T L g n f (piece hL hJ j h) with ha
  set U : ℝ → HN (n + 1) →L[ℂ] HN (n + 1) := fun τ => evoN T L g n (-(τ : ℂ) * Complex.I) with hU
  have hsum : fld T L g n f h = ∑ j, a j := by rw [ha, ← fld_sum, sum_piece]
  let q : Fin J → Fin J → ℝ → ℝ := fun j l τ => (⟪a j, U τ (a l)⟫_ℂ).im
  have hqc : ∀ j l, Continuous (q j l) := fun j l => continuous_im_fld hL hC hM h0 hG _ _
  have hS : ∀ τ, (⟪fld T L g n f h, U τ (fld T L g n f h)⟫_ℂ).im = ∑ j, ∑ l, q j l τ := fun τ => by
    rw [hsum, map_sum, sum_inner, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Complex.im_sum]
  -- two pieces near each other
  have near : ∀ j l τ, |τ| ≤ w → |q j l τ| ≤ 9 * B ^ 2 * w ^ 2 * √(1 + M) * ρ := fun j l τ hτ => by
    have e : q j l τ = (⟪a j, U τ (a l) - a l⟫_ℂ).im := by rw [inner_sub_right, Complex.sub_im, im_fld, sub_zero]
    rw [e]
    have k1 : ‖a j‖ ≤ 3 * B * w * √(1 + M) := (norm_fld_le hM _).trans (mul_le_mul_of_nonneg_right (l1_piece_le hL hJ hn j hB) (Real.sqrt_nonneg _))
    have k2 := piece_move hL hC hM h0 hG hJ hn l hB hη hN hτ
    calc |(⟪a j, U τ (a l) - a l⟫_ℂ).im| ≤ ‖⟪a j, U τ (a l) - a l⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖a j‖ * ‖U τ (a l) - a l‖ := norm_inner_le_norm _ _
      _ ≤ (3 * B * w * √(1 + M)) * (3 * B * w * ρ) := mul_le_mul k1 k2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- the integral of one pair
  let P : Fin J → Fin J → Prop := fun j l => 3 * w ≤ circDist L (node L J j) (node L J l)
  have pair : ∀ j l, ∫ τ in (0 : ℝ)..w, q j l τ ≤ (if P j l then |∫ τ in (0 : ℝ)..w, q j l τ| else 0) + (if P j l then 0 else 9 * B ^ 2 * w ^ 3 * √(1 + M) * ρ) := fun j l => by
    by_cases hP : P j l
    · rw [if_pos hP, if_pos hP, add_zero]; exact le_abs_self _
    · rw [if_neg hP, if_neg hP, zero_add]
      have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := w) (f := q j l) (C := 9 * B ^ 2 * w ^ 2 * √(1 + M) * ρ) fun τ hτ => by
        rw [uIoc_of_le hw0.le] at hτ
        rw [Real.norm_eq_abs]
        exact near j l τ (by rw [abs_of_pos hτ.1]; exact hτ.2)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hw0] at k
      refine (le_abs_self _).trans (k.trans (le_of_eq ?_)); ring
  have hint : ∫ τ in (0 : ℝ)..w, (⟪fld T L g n f h, U τ (fld T L g n f h)⟫_ℂ).im ≤ (63 * B ^ 2 * L * √(1 + M) * ρ + F / w ^ 2) * w ^ 2 := by
    simp only [hS]
    rw [intervalIntegral.integral_finsetSum fun j _ => (continuous_finsetSum _ fun l _ => hqc j l).intervalIntegrable _ _]
    have e1 : ∀ j, ∫ τ in (0 : ℝ)..w, ∑ l, q j l τ = ∑ l, ∫ τ in (0 : ℝ)..w, q j l τ := fun j =>
      intervalIntegral.integral_finsetSum fun l _ => (hqc j l).intervalIntegrable _ _
    simp only [e1]
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => pair j l).trans ?_
    simp only [Finset.sum_add_distrib]
    have b1 : ∑ j : Fin J, ∑ l : Fin J, (if P j l then 0 else 9 * B ^ 2 * w ^ 3 * √(1 + M) * ρ) ≤ 63 * B ^ 2 * L * √(1 + M) * ρ * w ^ 2 := by
      have c1 : ∀ j : Fin J, ∑ l : Fin J, (if P j l then 0 else 9 * B ^ 2 * w ^ 3 * √(1 + M) * ρ) ≤ 7 * (9 * B ^ 2 * w ^ 3 * √(1 + M) * ρ) := fun j => by
        have d1 : ∑ l : Fin J, (if P j l then 0 else 9 * B ^ 2 * w ^ 3 * √(1 + M) * ρ) =
            (Finset.univ.filter fun l : Fin J => ¬ P j l).card * (9 * B ^ 2 * w ^ 3 * √(1 + M) * ρ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          exact Finset.sum_congr rfl fun l _ => by by_cases hP : P j l <;> simp [hP]
        rw [d1]
        exact mul_le_mul_of_nonneg_right (card_neighbours_le hL hJ j) (by positivity)
      refine (Finset.sum_le_sum fun j _ => c1 j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e : (J : ℝ) * w = L := by rw [hw]; field_simp
      calc (J : ℝ) * (7 * (9 * B ^ 2 * w ^ 3 * √(1 + M) * ρ)) = 63 * B ^ 2 * ((J : ℝ) * w) * √(1 + M) * ρ * w ^ 2 := by ring
        _ = _ := by rw [e]
    have b2 : F / w ^ 2 * w ^ 2 = F := by field_simp
    rw [add_mul, b2]
    linarith [hF]
  have key := still_of_integral (bN T g n) (enK_nonneg T L g n) hw0 ht (fld_energy_le hL hC hM h0 hG hB) hint
  refine key.trans (add_le_add le_rfl ?_)
  calc w * (2 * C ^ 2 * G ^ 2 * B * l1 L n h) ≤ w * (2 * C ^ 2 * G ^ 2 * B * (B * L)) := by have := l1_le hL (n := n) hB; gcongr
    _ = _ := by ring

end one

/-! ## 3. Along the lattices -/

include hL in
/-- **Where distant pieces commute in the limit, the field on the vacuum is at rest.** -/
theorem rest_limit {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) {f : ℕ → Obs} {C G M : ℝ} (hC : ∀ k, Slope C (f k))
    (hM : ∀ k, ∀ i : Fin (p k + 1), ∫ z, (f k).1 (z i) ^ 4 * ‖vN T g (p k) z‖ ^ 2 ∂muN (p k + 1) ≤ M) (h0 : ∀ k, 0 ≤ g (p k)) (hG : ∀ k, g (p k) ≤ G) (h : Test L)
    (hfar : ∀ (h₁ h₂ : Test L) (w : ℝ), 0 < w → Apart h₁ h₂ w →
      Tendsto (fun k => ∫ τ in (0 : ℝ)..w, (⟪fld T L g (p k) (f k) h₁, evoN T L g (p k) (-(τ : ℂ) * Complex.I) (fld T L g (p k) (f k) h₂)⟫_ℂ).im) atTop (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖fld T L g (p k) (f k) h‖ ^ 2 - (⟪fld T L g (p k) (f k) h, evoN T L g (p k) ((t : ℝ) : ℂ) (fld T L g (p k) (f k) h)⟫_ℂ).re ≤ ε := by
  classical
  obtain ⟨B, hB0, hB⟩ := test_bound hL h
  have hM0 : 0 ≤ M := M_nonneg (hM 0)
  have hG0 : 0 ≤ G := (h0 0).trans (hG 0)
  -- the constants
  set Q : ℝ := 5 * t * (63 * B ^ 2 * L * √(1 + M)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set σ : ℝ := ε / (3 * (Q + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * (1 + M) / σ ^ 2)
  obtain ⟨N, hN⟩ := exists_nat_gt (9 * C ^ 2 * G ^ 2 / σ ^ 2)
  obtain ⟨R, hR⟩ := exists_nat_gt (48 * (1 + M) / σ ^ 2)
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (6 * C ^ 2 * G ^ 2 * B ^ 2 * L * L / ε)
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR
  have hJ₀0 : (0 : ℝ) < J₀ := lt_of_le_of_lt (by positivity) hJ₀
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast hm0 : 0 < m)
  set η : ℝ := 1 / m with hη
  have hη0 : 0 < η := by positivity
  let q : ℕ := 16 * N * m
  let Jj : ℕ → ℕ := fun j => 2 * J₀ * q ^ j
  have hmN : 0 < m := by exact_mod_cast hm0
  have hNN : 0 < N := by exact_mod_cast hN0
  have hJN : 0 < J₀ := by exact_mod_cast hJ₀0
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos (by norm_num) hNN) hmN
  have hJj : ∀ j, 2 ≤ Jj j := fun j => by
    have : 1 ≤ J₀ * q ^ j := Nat.mul_pos hJN (pow_pos hq j)
    show 2 ≤ 2 * J₀ * q ^ j
    rw [mul_assoc]; omega
  let W : ℕ → ℝ := fun j => L / (Jj j : ℕ)
  have hJj0 : ∀ j, (0 : ℝ) < (Jj j : ℕ) := fun j => by have := hJj j; exact_mod_cast (by omega : 0 < Jj j)
  have hW : ∀ j, 0 < W j := fun j => div_pos hL (hJj0 j)
  -- one scale follows the other
  let s : ℕ → ℝ := fun j => 4 * W j / η
  have hstep : ∀ j, s (j + 1) = W j / (4 * N) := fun j => by
    show 4 * (L / ((2 * J₀ * q ^ (j + 1) : ℕ) : ℝ)) / η = L / ((2 * J₀ * q ^ j : ℕ) : ℝ) / (4 * N)
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have e : ((q : ℕ) : ℝ) = 16 * N * m := by push_cast [q]; ring
    push_cast
    rw [pow_succ, hη]
    field_simp
    rw [e]; ring
  have hs0 : ∀ j, 0 ≤ s j := fun j => by have := hW j; positivity
  have hanti : Antitone s := antitone_nat_of_succ_le fun j => by
    rw [hstep]
    show W j / (4 * N) ≤ 4 * W j / η
    have := hW j
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNN
    rw [hη, div_div_eq_mul_div, div_one]
    calc W j / (4 * N) ≤ W j := div_le_self this.le (by linarith)
      _ ≤ 4 * W j * m := by nlinarith
  -- the largest width is small
  have hWsmall : ∀ j, 2 * C ^ 2 * G ^ 2 * B ^ 2 * L * W j ≤ ε / 3 := fun j => by
    have a1 : W j ≤ L / J₀ := by
      refine div_le_div_of_nonneg_left hL.le hJ₀0 ?_
      have : J₀ ≤ Jj j := by
        show J₀ ≤ 2 * J₀ * q ^ j
        have := Nat.one_le_pow j q hq
        nlinarith
      exact_mod_cast this
    have a2 : 2 * C ^ 2 * G ^ 2 * B ^ 2 * L * (L / J₀) ≤ ε / 3 := by
      rw [div_lt_iff₀ hε] at hJ₀
      rw [← mul_div_assoc, div_le_div_iff₀ hJ₀0 (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left a1 (by positivity)).trans a2
  -- the distant pieces at the finitely many scales
  have hFar : ∀ j, ∀ᶠ k in atTop, ∑ i, ∑ l, (if 3 * (L / (Jj j : ℕ)) ≤ circDist L (node L (Jj j) i) (node L (Jj j) l) then
      |∫ τ in (0 : ℝ)..(L / (Jj j : ℕ)), (⟪fld T L g (p k) (f k) (piece hL (hJj j) i h), evoN T L g (p k) (-(τ : ℂ) * Complex.I) (fld T L g (p k) (f k) (piece hL (hJj j) l h))⟫_ℂ).im|
        else 0) ≤ ε * W j ^ 2 / (15 * t + 1) := fun j => by
    have a : Tendsto (fun k => ∑ i, ∑ l, (if 3 * (L / (Jj j : ℕ)) ≤ circDist L (node L (Jj j) i) (node L (Jj j) l) then
      |∫ τ in (0 : ℝ)..(L / (Jj j : ℕ)), (⟪fld T L g (p k) (f k) (piece hL (hJj j) i h), evoN T L g (p k) (-(τ : ℂ) * Complex.I) (fld T L g (p k) (f k) (piece hL (hJj j) l h))⟫_ℂ).im|
        else 0)) atTop (𝓝 (∑ _i : Fin (Jj j), ∑ _l : Fin (Jj j), (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => ?_
      by_cases hP : 3 * (L / (Jj j : ℕ)) ≤ circDist L (node L (Jj j) i) (node L (Jj j) l)
      · simp only [if_pos hP]
        simpa using (hfar _ _ _ (hW j) (piece_apart hL (hJj j) hP h h)).abs
      · simp only [if_neg hP]; exact tendsto_const_nhds
    rw [show (∑ _i : Fin (Jj j), ∑ _l : Fin (Jj j), (0 : ℝ)) = 0 by simp] at a
    have := hW j
    exact a.eventually_le_const (by positivity)
  filter_upwards [(Finset.range R).eventually_all.2 fun j _ => hFar j, (Finset.range R).eventually_all.2 fun j _ => hp.eventually_ge_atTop (Jj j)] with k hk1 hk2
  -- a scale at which one point has little
  have hshare := sum_scales_le (bN T g (p k)) (enK_nonneg T L g (p k)) hanti hs0 (ptv T g (p k) (f k) 0) R
  obtain ⟨j, hj, hjle⟩ : ∃ j ∈ Finset.range R, ‖evoN T L g (p k) ((s (j + 1) : ℝ) : ℂ) (ptv T g (p k) (f k) 0) - evoN T L g (p k) ((s j : ℝ) : ℂ) (ptv T g (p k) (f k) 0)‖ ^ 2 ≤
      (1 + M) / R := by
    refine Finset.exists_le_of_sum_le (by simpa using (by exact_mod_cast hR0.ne' : R ≠ 0)) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hR0.ne']
    exact hshare.trans (norm_ptv_sq (hM k) 0)
  have hd : dOne T g L (p k) (f k) (L / (Jj j : ℕ)) η N ^ 2 ≤ (1 + M) / R := by
    rw [hstep] at hjle; exact hjle
  have hrho : √(rhoSq M C G (dOne T g L (p k) (f k) (L / (Jj j : ℕ)) η N) η N) ≤ σ := by
    rw [Real.sqrt_le_left hσ0.le, rhoSq]
    have b1 : η ^ 2 * (1 + M) ≤ σ ^ 2 / 3 := by
      rw [div_lt_iff₀ hσ2] at hm
      rw [hη, div_pow, one_pow, one_div, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    have b2 : 16 * ((1 + M) / R) ≤ σ ^ 2 / 3 := by
      rw [div_lt_iff₀ hσ2] at hR
      rw [← mul_div_assoc, div_le_div_iff₀ hR0 (by norm_num)]; linarith
    have b3 : 3 * C ^ 2 * G ^ 2 / N ≤ σ ^ 2 / 3 := by
      rw [div_lt_iff₀ hσ2] at hN
      rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
    linarith
  have key := rest_lattice hL (hC k) (hM k) (h0 k) (hG k) (hJj j) ((hk2 j hj).trans (Nat.le_succ _)) hB hη0 hN0 ht (hk1 j hj)
  refine key.trans ?_
  have c1 : 5 * t * (63 * B ^ 2 * L * √(1 + M) * √(rhoSq M C G (dOne T g L (p k) (f k) (L / (Jj j : ℕ)) η N) η N)) ≤ ε / 3 := by
    calc 5 * t * (63 * B ^ 2 * L * √(1 + M) * √(rhoSq M C G (dOne T g L (p k) (f k) (L / (Jj j : ℕ)) η N) η N)) =
          Q * √(rhoSq M C G (dOne T g L (p k) (f k) (L / (Jj j : ℕ)) η N) η N) := by rw [hQ]; ring
      _ ≤ Q * σ := mul_le_mul_of_nonneg_left hrho hQ0
      _ = ε / 3 * (Q / (Q + 1)) := by rw [hσ]; field_simp
      _ ≤ ε / 3 := mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have c2 : 5 * t * (ε * W j ^ 2 / (15 * t + 1) / (L / (Jj j : ℕ)) ^ 2) ≤ ε / 3 := by
    have hWj := hW j
    have e : ε * W j ^ 2 / (15 * t + 1) / (L / (Jj j : ℕ)) ^ 2 = ε / (15 * t + 1) := by
      show ε * W j ^ 2 / (15 * t + 1) / W j ^ 2 = _
      field_simp
    rw [e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have c3 := hWsmall j
  have c3' : 2 * C ^ 2 * G ^ 2 * B ^ 2 * L * (L / (Jj j : ℕ)) ≤ ε / 3 := c3
  rw [mul_add]
  linarith

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.l1_piece_le
#print axioms RH.GravityLaw.CircleTime.piece_move
#print axioms RH.GravityLaw.CircleTime.rest_lattice
#print axioms RH.GravityLaw.CircleTime.rest_limit
