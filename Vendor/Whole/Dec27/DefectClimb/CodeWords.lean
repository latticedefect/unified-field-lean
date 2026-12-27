import Vendor.Whole.Dec27.DefectClimb.FirstAngle
import Vendor.Whole.Dec12.OpenaiErh.DoublingChain
import Vendor.Whole.Dec25.RapidityPause.WordContraction
import Vendor.Whole.Dec25.ToricCode.SlabFlux
import Vendor.Whole.Dec25.ToricCode.SheetTension
import Vendor.Whole.Dec25.ToricCode.SheetHole
import Vendor.Whole.Dec25.YmChainJoins.FixedBox
import Vendor.Whole.Dec25.SpectralWeight.DoublingDefect

/-!
# Codes and words: the flux of the gauge theory climbs as the hole does, and a word contracts over the glued block

Tom, 2026-12-27: "shouldn the codes and word contraction be here".

**What the tree had**, used by name: the code of `m` bits and its transform (`RH.OpenAIERH.Tensor.code`, `walsh`, `walsh_walsh`), the rungs `D = 2^m` as holes (`DoublingChain`); the lattice code on the faces, whose
words that are not made of cubes have at least `L²` faces (`sq_le_weight`), and the weight `(a/M)^{L²}` of the one that has exactly `L²` (`planeFlux_term_bridge`); a pair of weights as a hole (`hole_of_weights`); a box
with a flux sector (`FluxBox`) and Wilson's lattice as one (`fluxBox_boxZ`), purity under doubling (`Spectral.double`), the area law on a slab (`slab_area_le`); ym_gap's step `κ = 4q/(q + 1)² = sech²`
(`kappa_eq_sech_sq`, `steady_contracts`).

**The code.**
* **`bit_adds`**: one more bit, `D ↦ 2D`, adds between `½ log 2` and `½ log 3` to the angle; `bits_angle`: `m` bits have the angle `½ m log 2` up to `½ log 2`. **`word_doubles`**: a word twice as long, `D ↦ D²`, has twice
  the angle up to `1/(D − 1)`. So one gluing is one doubling of the length of the word, not one more bit.
* `code_light`: the transform applied twice is light's eigenvalue `2√q cosh (off)`.
* **`walsh_weight`**: the transform carries the weight `t` for each 1 of a word to the weight `(1 − t)/(1 + t)`. **`horizon_dual`**: for `t = r₋/r₊` the second is `tanh (off)`, the defect over `2M`.
  **`temperature_code`**: `(2a κ₊)²` is the first weight times the square of the second. **`hottest_code`**: at the hottest hole they are `φ⁻³` and `φ⁻¹`.

**The flux of the gauge theory.** A box with weight `Z` and flux sector `F` is a hole with the horizons `Z − F` and `F`; `fluxOff Z F` is its angle.
* **`flux_doubles`**: doubling a period of the box at least doubles the angle, less `ℓ = ½ log 1/(1 − v)`, `1 − v` the purity. **`flux_climb`**: after `n` doublings the angle is at least `2^n (x − ℓ) + ℓ`.
* **`contraction_le_purity`**: `sech² (off) ≤ 2v`: the contraction of the flux's word is at most twice the defect of the box.
* **The two ends**, on Wilson's lattice. **`weak_box_angle`**: for `SU(2)` a box of fixed side has an angle below 1 at every large `β`. **`pure_box_angle`**: a box with defect at most `1/16`, `SU(N)`, has an angle of at least `3/2`.
  **`pure_box_climbs`**: from there `n` doublings of the period give at least `2^n`; **`pure_box_ratio`**: the flux sector is then at most `e^{−2·2^n}` of the other. **`climbs_of_smallBox`**: from `SmallBox`, and with no hypothesis
  for `β ≤ 1/14`. **`flux_area`**: with both sides of the plane doubled the angle goes with the area, `4^n`.

**The word.**
* **`word_step`**: the loss of a word pushed by the angle `off` contracts at each step by `(a/M)²`. `extremal_keeps`: by nothing at all exactly for the extremal hole. **`codeword_weight`**: the lightest word of the
  lattice code that is not made of cubes weighs `sech (off)` for each of its `L²` faces.
* **`gluing_squares`**: `n` gluings take the factor `κ` to at most `κ^{2^n}`.
* **`block_contracts`**: from the first angle of `c`, over the block of `2^K` steps the loss contracts by `sech² c`, one factor for every coupling `β`. **`steps_lose`**: the product of the `2^K` factors of the single
  steps is at least `e^{−c²/2^K}`, which tends to 1 (`steps_tendsto`). So the contraction is not in the steps, it is in the gluing: a bound for one step multiplied over the block gives nothing.

**What is not here.** ym_gap's `WordLossContraction` (`.lake/ym_gap/YMGap/LossContraction.lean`, in another build) asks for one step of time and one `κ < 1` for every word of the continuum theory. It is open. What is here is the hole's
model of it, and the flux sector of the lattice at a coupling where one box is pure (`SmallBox`; without a hypothesis for `β ≤ 1/14`). How the angle of a box gets from below 1 to `3/2` as its side grows at weak coupling is
the open step, link 5 of `LIVE_PROOF.md`. The flux is one word: the states without flux need their own bound, the first
term of `RH.OneBox.boxDefect_le`. The letters of the words, the averages over the icosians that vanish, are `unitSum_zero` in ym_gap's `IcosianOperators.lean`. The block of `2^K` steps is the Migdal–Kadanoff block and
**not a physical length**: `RH.YmChainJoins.blocked_length_unbounded`. That the flux sector of the first box is not empty is a hypothesis of the two statements with an angle; for odd `N` it is empty (`fluxZ_odd`), and
`pure_box_ratio` then says nothing.

**Triviality check.** `word_doubles` is `D² − 1 = (D − 1)(D + 1)`. `walsh_weight` is MacWilliams's identity for the whole space, known. `gluing_squares` is `cosh² x ≤ cosh 2x`. `flux_doubles` is `FluxBox.sq_le` and the purity read in the angle;
the angle makes it an additive recursion, and `contraction_le_purity` is what starts it. The tree had that bound: it is `RH.VortexJoins.two_fluxFrac_le_boxDefect`, `2φ(1 − φ) ≤ boxDefect`, read in the angle. `weak_box_angle` is `fluxFrac_two_ge` and `flux_area` is `flux_slab_of_boxDefect`, read in the angle. The horizons `7 : 1` in
`weak_box_angle` are those of rung 8 (`off_rung`); that is one number met twice, and no map is given.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open RH.KerrComplexTime (rp rm kp rp_add_rm)
open RH.BoostRotation (rapidity exp_rapidity vacuum_eq kappa_eq_sech_sq cosh_rapidity)
open RH.OpenAIERH.Tensor
open RH.ToricCode RH.OneBox
open Real

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### 1. The bits of a code and the length of a word -/

/-- The angle of the rung `D`. -/
theorem off_rung {D : ℝ} (hD : 2 < D) : off (rungMass D) (rungSpin D) = Real.log (D - 1) / 2 := by
  have h := (rung_hole (q := D - 1) (by linarith)).2.2.1
  rw [show D - 1 + 1 = D by ring] at h
  exact h

/-- **One more bit adds an angle**: between `½ log 2` and `½ log 3`. -/
theorem bit_adds {D : ℝ} (hD : 2 < D) :
    off (rungMass (2 * D)) (rungSpin (2 * D)) = off (rungMass D) (rungSpin D) + Real.log (2 + 1 / (D - 1)) / 2 ∧
      Real.log 2 / 2 ≤ Real.log (2 + 1 / (D - 1)) / 2 ∧ Real.log (2 + 1 / (D - 1)) / 2 ≤ Real.log 3 / 2 := by
  have hq : 0 < D - 1 := by linarith
  have h1 : 0 < 1 / (D - 1) := by positivity
  have h2 : 1 / (D - 1) ≤ 1 := (div_le_one hq).2 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [off_rung (by linarith), off_rung hD, ← add_div, ← Real.log_mul hq.ne' (by positivity)]
    congr 2; field_simp; ring
  · linarith [Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 + 1 / (D - 1))]
  · linarith [Real.log_le_log (by positivity) (by linarith : 2 + 1 / (D - 1) ≤ 3)]

/-- **`m` bits have the angle `½ m log 2`**, up to `½ log 2`. -/
theorem bits_angle {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) - 1) * Real.log 2 / 2 ≤ off (rungMass (2 ^ m)) (rungSpin (2 ^ m)) ∧ off (rungMass (2 ^ m)) (rungSpin (2 ^ m)) ≤ m * Real.log 2 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h2 : (2 : ℝ) ≤ 2 ^ k := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (by omega : 1 ≤ k)
  have e : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [off_rung (by rw [e]; linarith)]
  constructor
  · have := Real.log_le_log (by positivity) (by rw [e]; linarith : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) - 1)
    rw [Real.log_pow] at this
    push_cast; linarith
  · have := Real.log_le_log (by rw [e]; linarith) (by linarith : (2 : ℝ) ^ (k + 1) - 1 ≤ 2 ^ (k + 1))
    rw [Real.log_pow] at this
    linarith

/-- **A word twice as long has twice the angle**, up to `1/(D − 1)`: at `D = 2^m` this is `m ↦ 2m`. -/
theorem word_doubles {D : ℝ} (hD : 2 < D) :
    2 * off (rungMass D) (rungSpin D) ≤ off (rungMass (D ^ 2)) (rungSpin (D ^ 2)) ∧
      off (rungMass (D ^ 2)) (rungSpin (D ^ 2)) ≤ 2 * off (rungMass D) (rungSpin D) + 1 / (D - 1) := by
  have hq : 0 < D - 1 := by linarith
  have h1 : 0 < 2 / (D - 1) := by positivity
  have e : Real.log (D ^ 2 - 1) = 2 * Real.log (D - 1) + Real.log (1 + 2 / (D - 1)) := by
    rw [show 2 * Real.log (D - 1) = Real.log ((D - 1) ^ 2) by rw [Real.log_pow]; norm_num, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have h3 : 0 ≤ Real.log (1 + 2 / (D - 1)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (1 + 2 / (D - 1)) ≤ 2 / (D - 1) := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / (D - 1))]
  have h5 : 2 / (D - 1) = 2 * (1 / (D - 1)) := by ring
  rw [off_rung (D := D ^ 2) (by nlinarith), off_rung hD, e]
  constructor <;> linarith

/-- **The code's transform applied twice is light's eigenvalue**, `2√q cosh (off)` at `q = 2^m − 1`. -/
theorem code_light {m : ℕ} (hm : 2 ≤ m) (T : Cube m → ℝ) :
    walsh ℝ (walsh ℝ T) = (2 * √((2 : ℝ) ^ m - 1) * cosh (off (rungMass (2 ^ m)) (rungSpin (2 ^ m)))) • T := by
  have h4 : (4 : ℝ) ≤ 2 ^ m := by have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hm; norm_num at this; exact this
  have h := vacuum_eq (q := (2 : ℝ) ^ m - 1) (by linarith)
  rw [walsh_walsh, off_rung (by linarith)]
  congr 1
  rw [rapidity] at h
  linarith

/-! ### 2. The transform exchanges the ratio of the horizons and the defect -/

/-- **The transform of a weight**: `t` for each 1 of a word goes to `(1 − t)/(1 + t)` for each 1. -/
theorem walsh_weight {n : ℕ} {t : ℝ} (ht : 1 + t ≠ 0) (y : Cube n) :
    walsh ℝ (fun x => ∏ i, t ^ (x i).val) y = (1 + t) ^ n * ∏ i, ((1 - t) / (1 + t)) ^ (y i).val := by
  have h : ∀ x : Cube n, (∏ i, t ^ (x i).val) * code ℝ n (x, y) = ∏ i, t ^ (x i).val * hole ℝ (x i, y i) := fun x => by
    rw [code_eq_tpow, OAI.NumberTheory.Transcendence.Tensor.tpow_apply, ← Finset.prod_mul_distrib]
  have h1 : ∀ s : Fin 2, ∑ u : Fin 2, t ^ u.val * hole ℝ (u, s) = (1 + t) * ((1 - t) / (1 + t)) ^ s.val := fun s => by
    fin_cases s
    · simp [hole, Fin.sum_univ_two]
    · simp [hole, Fin.sum_univ_two]; field_simp; ring
  unfold walsh
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i u => t ^ u.val * hole ℝ (u, y i))]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

section Hole

variable {M a : ℝ}

theorem ratio_exp (h : a ≤ M) (ha : 0 < a) : rm M a / rp M a = exp (-(2 * off M a)) := by
  obtain ⟨h1, h2⟩ := horizons_exp h ha
  rw [h1, h2, mul_div_mul_left _ _ ha.ne', ← exp_sub]; congr 1; ring

/-- **The dual of the ratio of the horizons is `tanh (off)`**, the defect over `2M`. -/
theorem horizon_dual (h : a ≤ M) (ha : 0 < a) :
    (1 - rm M a / rp M a) / (1 + rm M a / rp M a) = tanh (off M a) ∧ tanh (off M a) = defect M a / (2 * M) := by
  have hm := mass_eq h ha
  have hd := defect_eq h ha
  have hc := cosh_pos (off M a)
  refine ⟨?_, ?_⟩
  · rw [ratio_exp h ha, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
    generalize off M a = x
    have e : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; ring
    have e1 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    have hp := exp_pos x
    have hn := exp_pos (-x)
    rw [e, div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * exp (-x)) * e1
  · rw [hd, tanh_eq_sinh_div_cosh]
    generalize off M a = x at *
    rw [hm]; field_simp

/-- **The temperature is made of the two weights**: `(2a κ₊)² = t · t*²`, `t = r₋/r₊` and `t* = (1 − t)/(1 + t)`. -/
theorem temperature_code (h : a ≤ M) (ha : 0 < a) :
    (2 * a * kp M a) ^ 2 = rm M a / rp M a * ((1 - rm M a / rp M a) / (1 + rm M a / rp M a)) ^ 2 := by
  rw [(horizon_dual h ha).1, ratio_exp h ha, temperature_eq h ha, mul_pow, ← exp_nat_mul]
  push_cast; rw [mul_neg]; ring

open scoped goldenRatio in
/-- **At the hottest hole the weight is `φ⁻³` and its dual `φ⁻¹`.** -/
theorem hottest_code (h : a ≤ M) (ha : 0 < a) (hT : (2 * a * kp M a) ^ 2 = φ⁻¹ ^ 5) : rm M a / rp M a = φ⁻¹ ^ 3 ∧ tanh (off M a) = φ⁻¹ := by
  have h3 := (hottest_golden h ha).2.1 hT
  refine ⟨h3, ?_⟩
  rw [← (horizon_dual h ha).1, h3]
  have hp0 : 0 < φ⁻¹ := inv_pos.2 goldenRatio_pos
  have hp : (φ⁻¹ : ℝ) ^ 2 + φ⁻¹ - 1 = 0 := by
    have h1 : φ⁻¹ = φ - 1 := RH.Connect.H4Fold.inv_gold_eq
    rw [h1]; linear_combination goldenRatio_sq
  generalize φ⁻¹ = p at *
  rw [div_eq_iff (by positivity)]
  linear_combination (-(p ^ 2) - 1) * hp

end Hole

/-! ### 3. The flux of a box climbs -/

/-- **The angle of a flux sector**: of the hole with the horizons `Z − F` and `F`. -/
def fluxOff (Z F : ℝ) : ℝ := off (Z / 2) (√(Z ^ 2 - (Z - 2 * F) ^ 2) / 2)

section Weights

variable {Z F : ℝ}

theorem flux_hole (hF : 0 < F) (h : 2 * F ≤ Z) :
    √(Z ^ 2 - (Z - 2 * F) ^ 2) / 2 ≤ Z / 2 ∧ 0 < √(Z ^ 2 - (Z - 2 * F) ^ 2) / 2 ∧
      rp (Z / 2) (√(Z ^ 2 - (Z - 2 * F) ^ 2) / 2) = Z - F ∧ rm (Z / 2) (√(Z ^ 2 - (Z - 2 * F) ^ 2) / 2) = F := by
  have hZ : 0 < Z := by linarith
  obtain ⟨h1, h2, -, -⟩ := hole_of_weights hZ (by linarith : 0 ≤ Z - 2 * F) (by linarith)
  refine ⟨?_, ?_, by rw [h1]; ring, by rw [h2]; ring⟩
  · have : √(Z ^ 2 - (Z - 2 * F) ^ 2) ≤ Z := by
      rw [Real.sqrt_le_left hZ.le]; nlinarith [sq_nonneg (Z - 2 * F)]
    linarith
  · have : 0 < Z ^ 2 - (Z - 2 * F) ^ 2 := by nlinarith
    positivity

/-- **The horizons are the two weights**: `e^{−2 off} = F/(Z − F)`; and `tanh (off)` is the twist `(Z − 2F)/Z`, the transform of the pair. -/
theorem fluxOff_eq (hF : 0 < F) (h : 2 * F ≤ Z) :
    exp (-(2 * fluxOff Z F)) = F / (Z - F) ∧ tanh (fluxOff Z F) = (Z - 2 * F) / Z ∧ 1 / cosh (fluxOff Z F) ^ 2 = 1 - ((Z - 2 * F) / Z) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := flux_hole hF h
  have hZF : 0 < Z - F := by linarith
  have hZ : 0 < Z := by linarith
  have e : tanh (fluxOff Z F) = (Z - 2 * F) / Z := by
    rw [fluxOff, ← (horizon_dual h1 h2).1, h3, h4]; field_simp; ring
  refine ⟨by rw [fluxOff, ← ratio_exp h1 h2, h3, h4], e, ?_⟩
  rw [← e, RH.RapidityFreeze.one_sub_tanh_sq]

theorem fluxOff_nonneg (hF : 0 < F) (h : 2 * F ≤ Z) : 0 ≤ fluxOff Z F := by
  obtain ⟨h1, h2, -, -⟩ := flux_hole hF h
  exact off_nonneg h1 h2

end Weights

section Climb

variable {Z F : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- **Doubling a period of the box doubles the angle of its flux**, less `½ log 1/(1 − v)`, `1 − v` the purity. -/
theorem flux_doubles (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) {v : ℝ} (hv : v ≤ 2 / 3) (hp : 1 - v ≤ Z (2 * t) a b c / Z t a b c ^ 2)
    (hF : 0 < F t a b c) (hF2 : 0 < F (2 * t) a b c) :
    2 * fluxOff (Z t a b c) (F t a b c) + Real.log (1 - v) / 2 ≤ fluxOff (Z (2 * t) a b c) (F (2 * t) a b c) := by
  have hZ := h.box.pos t a b c
  have h1 := h.lt_half t a b c ht
  have h2 := h.lt_half (2 * t) a b c (by omega)
  have h3 := h.sq_le t a b c ht
  rw [le_div_iff₀ (by positivity)] at hp
  obtain ⟨e1, -, -⟩ := fluxOff_eq hF h1.le
  obtain ⟨e2, -, -⟩ := fluxOff_eq hF2 h2.le
  generalize fluxOff (Z t a b c) (F t a b c) = x at *
  generalize fluxOff (Z (2 * t) a b c) (F (2 * t) a b c) = x' at *
  generalize Z t a b c = z at *
  generalize Z (2 * t) a b c = z' at *
  generalize F t a b c = f at *
  generalize F (2 * t) a b c = f' at *
  have hv1 : 0 < 1 - v := by linarith
  have hzf : 0 < z - f := by linarith
  have hzf' : 0 < z' - f' := by linarith
  have key : f' / (z' - f') ≤ (f / (z - f)) ^ 2 / (1 - v) := by
    rw [div_pow, div_div, div_le_div_iff₀ hzf' (by positivity)]
    have k1 : 0 ≤ (1 - v) * (2 * z - f) - f := by nlinarith
    have k2 : 0 ≤ f ^ 2 * (z' - (1 - v) * z ^ 2) := mul_nonneg (sq_nonneg f) (by linarith)
    have k3 : 0 ≤ (f ^ 2 - f') * (f ^ 2 + (z - f) ^ 2 * (1 - v)) := mul_nonneg (by linarith) (by positivity)
    have k4 : 0 ≤ f ^ 3 * ((1 - v) * (2 * z - f) - f) := mul_nonneg (by positivity) k1
    nlinarith
  rw [← e1, ← e2, ← exp_nat_mul] at key
  rw [← Real.exp_log hv1] at key
  rw [← exp_sub, exp_le_exp] at key
  push_cast at key; linarith

/-- The purity stays at every doubling. -/
theorem purity_stays (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 8) (hp : 1 - v ≤ Z (2 * t) a b c / Z t a b c ^ 2) (n : ℕ) :
    1 - v ≤ Z (2 * (2 ^ n * t)) a b c / Z (2 ^ n * t) a b c ^ 2 := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    have h1 : 2 ≤ 2 ^ n * t := ht.trans (Nat.le_mul_of_pos_left t (by positivity))
    have h2 := (h.box.spec a b c).double h1 (h.box.pos _ _ _ _) (h.box.pos _ _ _ _) hv ih
    rw [show 2 ^ (n + 1) * t = 2 * (2 ^ n * t) by ring]
    refine le_trans ?_ h2
    nlinarith

/-- **The flux of the box climbs as the hole does**: `n` doublings of the period give at least `2^n (x − ℓ) + ℓ`, with `x` the first angle and `ℓ = ½ log 1/(1 − v)` the loss. -/
theorem flux_climb (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 8) (hp : 1 - v ≤ Z (2 * t) a b c / Z t a b c ^ 2)
    (hF : ∀ n, 0 < F (2 ^ n * t) a b c) (n : ℕ) :
    2 ^ n * (fluxOff (Z t a b c) (F t a b c) + Real.log (1 - v) / 2) - Real.log (1 - v) / 2 ≤ fluxOff (Z (2 ^ n * t) a b c) (F (2 ^ n * t) a b c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 ≤ 2 ^ n * t := ht.trans (Nat.le_mul_of_pos_left t (by positivity))
    have e : 2 ^ (n + 1) * t = 2 * (2 ^ n * t) := by ring
    have h2 := flux_doubles h h1 a b c (by linarith) (purity_stays h ht a b c hv0 hv hp n) (hF n) (by rw [← e]; exact hF (n + 1))
    rw [e]
    refine le_trans ?_ h2
    rw [pow_succ]; linarith

/-- **The contraction of the flux is at most twice the defect of the box**, when the sector without flux is at most squared too. -/
theorem contraction_le_purity (h : FluxBox Z F) {t : ℕ} (ht : 2 ≤ t) (a b c : ℕ) {v : ℝ} (hp : 1 - v ≤ Z (2 * t) a b c / Z t a b c ^ 2) (hF : 0 < F t a b c)
    (hP : Z (2 * t) a b c - F (2 * t) a b c ≤ (Z t a b c - F t a b c) ^ 2) : 1 / cosh (fluxOff (Z t a b c) (F t a b c)) ^ 2 ≤ 2 * v := by
  have hZ := h.box.pos t a b c
  have h3 := h.sq_le t a b c ht
  rw [(fluxOff_eq hF (h.lt_half t a b c ht).le).2.2]
  rw [le_div_iff₀ (by positivity)] at hp
  have e : 1 - ((Z t a b c - 2 * F t a b c) / Z t a b c) ^ 2 = (Z t a b c ^ 2 - (Z t a b c - 2 * F t a b c) ^ 2) / Z t a b c ^ 2 := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

/-- A sum of powers that is positive at one period is positive at every period. -/
theorem spectral_pos {z : ℕ → ℝ} (h : Spectral z) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hz : 0 < z m) : 0 < z n := by
  obtain ⟨ι, lam, h0, hs⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, lam i ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := hs m hm
    simp only [hc, zero_pow (by omega : m ≠ 0)] at h1
    exact hz.ne' (h1.unique hasSum_zero)
  exact (pow_pos ((h0 i).lt_of_ne' hi) n).trans_le (le_hasSum (hs n hn) i fun j _ => pow_nonneg (h0 j) n)

/-- An angle whose `sech²` is at most `1/8` is at least `3/2`. -/
theorem angle_of_contraction {x : ℝ} (hx : 0 ≤ x) (h : 1 / cosh x ^ 2 ≤ 1 / 8) : 3 / 2 ≤ x := by
  by_contra hc
  have h1 : cosh x ≤ exp ((3 / 2 : ℝ) / 2) ^ 2 := by
    have : cosh x ≤ exp x := by rw [cosh_eq]; linarith [exp_le_exp.2 (by linarith : -x ≤ x)]
    refine this.trans ?_
    rw [← exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith [not_le.1 hc])
  have hx2 : cosh x < cosh (3 / 2) := cosh_lt_cosh.2 (by rw [abs_of_nonneg hx, abs_of_nonneg (by norm_num)]; exact not_le.1 hc)
  have he : exp (3 / 2) < 4.5 := by
    have h2 := exp_one_lt_d9
    have h3 : exp (3 / 2) ^ 2 = exp 1 ^ 3 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
    have h4 : exp 1 ^ 3 < 2.7182818286 ^ 3 := pow_lt_pow_left₀ h2 (exp_pos _).le (by norm_num)
    have h5 := exp_pos (3 / 2)
    by_contra hh
    have h6 := pow_le_pow_left₀ (by norm_num) (not_lt.1 hh) 2
    rw [h3] at h6
    norm_num at h4 h6; linarith
  have hn : exp (-(3 / 2)) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have h7 : cosh x < 2.75 := by rw [cosh_eq (3 / 2)] at hx2; linarith
  have h8 := cosh_pos x
  rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h
  nlinarith

end Climb

open StatementsV3 in
/-- **The strong end**: on Wilson's lattice, `SU(N)`, a central `z` with `z² = 1`, `β ≥ 0`, a box with defect at most `1/16` whose flux sector is not empty has an angle of at least `3/2`. -/
theorem pure_box_angle (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hd : boxDefect N β L₀ ≤ 1 / 16)
    (hF0 : 0 < fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) :
    3 / 2 ≤ fluxOff (boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) (fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) := by
  have hB := fluxBox_boxZ N hz hz2 hβ
  have hp : 1 - boxDefect N β L₀ ≤ boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 := by unfold boxDefect; linarith
  have : NeZero L₀ := ⟨by omega⟩
  have : NeZero (2 * L₀) := ⟨by omega⟩
  have hP : boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) - fluxZ N hz hz2 β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) ≤
      (boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) - fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) ^ 2 := by
    rw [boxZ_eq_sec N hz hz2, boxZ_eq_sec N hz hz2, add_sub_cancel_right, add_sub_cancel_right]
    exact (spectral_noFlux hβ (2 * L₀) (2 * L₀) (2 * L₀)).sq_le hL₀
  exact angle_of_contraction (fluxOff_nonneg hF0 (hB.lt_half L₀ _ _ _ hL₀).le) ((contraction_le_purity hB hL₀ _ _ _ hp hF0 hP).trans (by linarith))

open StatementsV3 in
/-- **The weak end**: for `SU(2)` a box of fixed side has, at every large enough `β`, a flux sector that is not empty and an angle below 1. Its weight is at least `1/8 − ε` (`RH.YmChainJoins.fluxFrac_two_ge`), so its horizons
are at most `7 : 1`, up to `ε`. -/
theorem weak_box_angle {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : ∀ᶠ β : ℝ in Filter.atTop,
    0 < fluxZ 2 negOne_central negOne_sq β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ∧
      fluxOff (boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) (fluxZ 2 negOne_central negOne_sq β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) < 1 := by
  filter_upwards [RH.YmChainJoins.fluxFrac_two_ge hL₀ (ε := 1 / 200) (by norm_num), Filter.eventually_ge_atTop 0] with β h hβ
  have hB := fluxBox_boxZ 2 negOne_central negOne_sq hβ
  have hZ := hB.box.pos L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h2 := hB.lt_half L₀ (2 * L₀) (2 * L₀) (2 * L₀) hL₀
  unfold fluxFrac at h
  rw [le_div_iff₀ hZ] at h
  have hF : 0 < fluxZ 2 negOne_central negOne_sq β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := lt_of_lt_of_le (by positivity) (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3 / 25 : ℝ) ≤ 1 / 8 - 1 / 200) hZ.le) h)
  refine ⟨hF, ?_⟩
  obtain ⟨e, -, -⟩ := fluxOff_eq hF h2.le
  generalize fluxOff _ _ = x at *
  generalize fluxZ 2 negOne_central negOne_sq β L₀ (2 * L₀) (2 * L₀) (2 * L₀) = f at *
  generalize boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) = w at *
  have h3 : exp (-2) < 3 / 22 := by
    have h4 := exp_one_gt_d9
    have h5 : (2.7182818283 : ℝ) ^ 2 < exp 1 ^ 2 := pow_lt_pow_left₀ h4 (by norm_num) two_ne_zero
    rw [← exp_nat_mul] at h5
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    norm_num at h5 ⊢; linarith
  have h6 : 3 / 22 ≤ f / (w - f) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have h7 := h3.trans_le (h6.trans_eq e.symm)
  rw [exp_lt_exp] at h7
  linarith

open StatementsV3 in
/-- **From a pure box the angle doubles for ever**: if the defect of the box `L₀` is at most `1/16`, the angle of the flux on `2^n L₀ × (2L₀)³` is at least `2^n`. The flux sector of the first box must not be empty;
`pure_box_ratio` is without that. -/
theorem pure_box_climbs (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hd : boxDefect N β L₀ ≤ 1 / 16)
    (hF0 : 0 < fluxZ N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀)) (n : ℕ) :
    2 ^ n ≤ fluxOff (boxZ N β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀)) (fluxZ N hz hz2 β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀)) := by
  have hv0 := boxDefect_nonneg' N hβ hL₀
  have hp : 1 - boxDefect N β L₀ ≤ boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 := by unfold boxDefect; linarith
  have hF : ∀ n, 0 < fluxZ N hz hz2 β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀) := fun n =>
    spectral_pos ((boxTwist N hz hz2 β (2 * L₀) (2 * L₀) (2 * L₀)).spectral_sec (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) (by norm_num)) hL₀
      (hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))) hF0
  have h2 := pure_box_angle N hz hz2 hβ hL₀ hd hF0
  have h3 := flux_climb (fluxBox_boxZ N hz hz2 hβ) hL₀ (2 * L₀) (2 * L₀) (2 * L₀) hv0 (by linarith) hp hF n
  have h4 : -(1 / 15) ≤ Real.log (1 - boxDefect N β L₀) := by
    have h5 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - boxDefect N β L₀)
    have h6 : (1 - boxDefect N β L₀)⁻¹ ≤ (15 / 16)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    norm_num at h6; linarith
  have h7 : Real.log (1 - boxDefect N β L₀) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h8 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

open StatementsV3 in
/-- **The same on the two weights, with no word on the flux**: on `2^n L₀ × (2L₀)³` the flux sector is at most `e^{−2·2^n}` of the sector without flux. -/
theorem pure_box_ratio (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hd : boxDefect N β L₀ ≤ 1 / 16) (n : ℕ) :
    fluxZ N hz hz2 β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / noFluxZ N hz hz2 β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀) ≤ exp (-(2 * 2 ^ n)) := by
  have hn : 2 ≤ 2 ^ n * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have : NeZero (2 ^ n * L₀) := ⟨by omega⟩
  have hsp := (boxTwist N hz hz2 β (2 * L₀) (2 * L₀) (2 * L₀)).spectral_sec (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) (s := -1) (by norm_num)
  rcases (fluxZ_nonneg (hz := hz) (hz2 := hz2) hβ hn (2 * L₀) (2 * L₀) (2 * L₀)).eq_or_lt with h0 | h0
  · rw [← h0, zero_div]; exact (exp_pos _).le
  · have h1 := pure_box_climbs N hz hz2 hβ hL₀ hd (spectral_pos hsp hn hL₀ h0) n
    have h2 := (fluxOff_eq h0 ((fluxBox_boxZ N hz hz2 hβ).lt_half _ (2 * L₀) (2 * L₀) (2 * L₀) hn).le).1
    have e : noFluxZ N hz hz2 β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀) =
        boxZ N β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀) - fluxZ N hz hz2 β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀) := by rw [boxZ_eq_sec N hz hz2]; ring
    rw [e, ← h2]
    exact exp_le_exp.2 (by linarith)

open StatementsV3 in
/-- **The one box is the strong end.** Where `SmallBox N β` holds, a side `L₀` is there from which the flux climbs. For `β ≤ 1/14` it holds with no hypothesis (`RH.SpectralWeight.smallBox_fourteenth`). -/
theorem climbs_of_smallBox (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox N β ∨ β ≤ 1 / 14) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ n : ℕ,
      fluxZ N hz hz2 β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / noFluxZ N hz hz2 β (2 ^ n * L₀) (2 * L₀) (2 * L₀) (2 * L₀) ≤ exp (-(2 * 2 ^ n)) := by
  obtain ⟨L₀, hL₀, hd⟩ := h.elim id (RH.SpectralWeight.smallBox_fourteenth N hβ)
  exact ⟨L₀, hL₀, pure_box_ratio N hz hz2 hβ hL₀ (by linarith)⟩

open StatementsV3 in
/-- **With both sides of the plane doubled the angle goes with the area**, `4^n`: a word of the lattice code that is not made of cubes has `L²` faces. -/
theorem flux_area (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hd : boxDefect N β L₀ ≤ 1 / 16) (n : ℕ)
    (hF : 0 < fluxZ N hz hz2 β (2 ^ n * L₀) (2 * (2 ^ n * L₀)) (2 * L₀) (2 * L₀)) :
    (4 ^ n * Real.log (15 / 8) - Real.log 2) / 2 ≤
      fluxOff (boxZ N β (2 ^ n * L₀) (2 * (2 ^ n * L₀)) (2 * L₀) (2 * L₀)) (fluxZ N hz hz2 β (2 ^ n * L₀) (2 * (2 ^ n * L₀)) (2 * L₀) (2 * L₀)) := by
  have h1 := flux_slab_of_boxDefect N hz hz2 hβ hL₀ hd n
  have h2 := (fluxBox_boxZ N hz hz2 hβ).lt_half (2 ^ n * L₀) (2 * (2 ^ n * L₀)) (2 * L₀) (2 * L₀) (hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨e, -, -⟩ := fluxOff_eq hF h2.le
  generalize fluxOff _ _ = x at *
  generalize fluxZ N hz hz2 β _ _ _ _ = f at *
  generalize boxZ N β _ _ _ _ = w at *
  have hw : 0 < w := by linarith
  have h3 : exp (-(2 * x)) ≤ 2 * (8 / 15 : ℝ) ^ 4 ^ n := by
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 two_pos.le)
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hw]; nlinarith
  have h4 := Real.log_le_log (exp_pos _) h3
  rw [Real.log_exp, Real.log_mul two_ne_zero (by positivity), Real.log_pow, show (8 / 15 : ℝ) = (15 / 8)⁻¹ by norm_num, Real.log_inv] at h4
  push_cast at h4; linarith

/-! ### 4. The word -/

/-- **The loss of a word contracts at each step by `(a/M)²`.** -/
theorem word_step {M a t : ℝ} (h : a ≤ M) (ha : 0 < a) (ht : 0 ≤ t) :
    1 - tanh (off M a * (t + 1)) ^ 2 ≤ (a / M) ^ 2 * (1 - tanh (off M a * t) ^ 2) := by
  have hs := RH.RapidityPause.steady_contracts (off_nonneg h ha) zero_le_one ht
  have hr : rapidity (exp (2 * (off M a * 1))) = off M a := by rw [rapidity, Real.log_exp]; ring
  rw [kappa_eq_sech_sq (exp_pos _), hr] at hs
  have e : (a / M) ^ 2 = 1 / cosh (off M a) ^ 2 := by
    have hm := mass_eq h ha
    have hc := cosh_pos (off M a)
    generalize off M a = x at *
    rw [hm]; field_simp
  rwa [e]

/-- **Nothing is lost exactly when the hole is extremal.** -/
theorem extremal_keeps {M a : ℝ} (h : a ≤ M) (ha : 0 < a) : (a / M) ^ 2 = 1 ↔ a = M := by
  have hM : 0 < M := ha.trans_le h
  rw [pow_eq_one_iff_of_nonneg (div_pos ha hM).le two_ne_zero, div_eq_one_iff_eq hM.ne']

open RH.CubeGlue StatementsV3 YMCentre.Toy2D in
/-- **The lightest word of the lattice code**: a word that is not made of cubes has at least `L²` faces, and the one that has exactly `L²` weighs `sech (off)` for each face, `off` the angle of the hole of `q`; the square of the
face's weight is ym_gap's contraction `4q/(q + 1)²`. -/
theorem codeword_weight {L : ℕ} [NeZero L] {q : ℝ} (hq : 1 < q) (r : Pair) (y : LatticeSite L) :
    (∀ c ∈ faceCode (ZMod 2) L, c ∉ cubes (ZMod 2) L → L ^ 2 ≤ (Finset.univ.filter fun p => c p ≠ 0).card) ∧
      (∏ p, (((planeFlux r y 1 p : ℕ) : ℝ) + 1) * kappa (2 * RH.ClassGaugeBridge.couplingStar q) (planeFlux r y 1 p)) * fluxAmp (planeFlux r y 1) =
        (1 / cosh (off ((q + 1) / 4) (√q / 2))) ^ L ^ 2 ∧
      (1 / cosh (off ((q + 1) / 4) (√q / 2))) ^ 2 = 4 * q / (q + 1) ^ 2 := by
  have h0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 h0
  have e : off ((q + 1) / 4) (√q / 2) = rapidity q := (rung_hole hq).2.2.1
  refine ⟨fun c hc h => sq_le_weight hc h, ?_, ?_⟩
  · rw [planeFlux_term_bridge hq r y, e, cosh_rapidity h0]
    congr 1; field_simp; ring
  · rw [e, kappa_eq_sech_sq h0, div_pow, one_pow]

theorem cosh_pow_le {x : ℝ} (n : ℕ) : cosh x ^ 2 ^ n ≤ cosh (2 ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := one_le_cosh (2 ^ n * x)
    have h2 := pow_le_pow_left₀ (by have := cosh_pos x; positivity) ih 2
    rw [← pow_mul, ← pow_succ] at h2
    rw [show (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) by ring, cosh_two_mul, sinh_sq]
    nlinarith

/-- **`n` gluings take the contraction `κ` to at most `κ^{2^n}`.** -/
theorem gluing_squares (x : ℝ) (n : ℕ) : 1 / cosh (2 ^ n * x) ^ 2 ≤ (1 / cosh x ^ 2) ^ 2 ^ n := by
  have h1 := cosh_pos x
  rw [div_pow, one_pow, ← pow_mul, mul_comm 2, pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (cosh_pow_le n) 2)

/-- **Over the glued block one factor for every coupling**: from the first angle of `c`, the loss contracts by `sech² c` over the `2^K` steps of the block, whatever `β` is. -/
theorem block_contracts {c β t : ℝ} (hc : 0 < c) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    1 - tanh (firstAngle c hβ * (t + 2 ^ RH.WeakCoupling.blockSteps hβ)) ^ 2 ≤ 1 / cosh c ^ 2 * (1 - tanh (firstAngle c hβ * t) ^ 2) ∧ 1 / cosh c ^ 2 < 1 := by
  have hs := RH.RapidityPause.steady_contracts (firstAngle_pos hc hβ).le (by positivity : (0 : ℝ) ≤ 2 ^ RH.WeakCoupling.blockSteps hβ) ht
  have e : firstAngle c hβ * 2 ^ RH.WeakCoupling.blockSteps hβ = c := by unfold firstAngle; field_simp
  have hr : rapidity (exp (2 * c)) = c := by rw [rapidity, Real.log_exp]; ring
  rw [e, kappa_eq_sech_sq (exp_pos _), hr] at hs
  refine ⟨hs, ?_⟩
  have h1 := one_lt_cosh.2 hc.ne'
  rw [div_lt_one (by positivity)]
  nlinarith

/-- **Step by step the contraction is lost**: the product of the `2^n` factors of the single steps is at least `e^{−c²/2^n}`. -/
theorem steps_lose (c : ℝ) (n : ℕ) : exp (-(c ^ 2 / 2 ^ n)) ≤ (1 / cosh (c / 2 ^ n) ^ 2) ^ 2 ^ n ∧ (1 / cosh (c / 2 ^ n) ^ 2) ^ 2 ^ n ≤ 1 := by
  have hc := cosh_pos (c / 2 ^ n)
  constructor
  · have h1 := pow_le_pow_left₀ hc.le (cosh_le_exp_half_sq (c / 2 ^ n)) 2
    have h2 : exp (-((c / 2 ^ n) ^ 2)) ≤ 1 / cosh (c / 2 ^ n) ^ 2 := by
      rw [exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) (h1.trans (le_of_eq ?_))
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    have h3 := pow_le_pow_left₀ (exp_pos _).le h2 (2 ^ n)
    refine le_trans (le_of_eq ?_) h3
    rw [← exp_nat_mul]; congr 1; push_cast; field_simp
  · refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (one_le_cosh _)

/-- The product of the single steps tends to 1, while the block keeps `sech² c`. -/
theorem steps_tendsto (c : ℝ) : Filter.Tendsto (fun n : ℕ => (1 / cosh (c / 2 ^ n) ^ 2) ^ 2 ^ n) Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun n => (steps_lose c n).1) (fun n => (steps_lose c n).2)
  have h1 : Filter.Tendsto (fun n : ℕ => c ^ 2 / 2 ^ n) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (c ^ 2)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow]; rfl
  have h2 : Filter.Tendsto (fun n : ℕ => exp (-(c ^ 2 / 2 ^ n))) Filter.atTop (nhds (exp (-0))) := (continuous_exp.tendsto _).comp h1.neg
  rwa [neg_zero, exp_zero] at h2

end RH.DefectClimb

end
