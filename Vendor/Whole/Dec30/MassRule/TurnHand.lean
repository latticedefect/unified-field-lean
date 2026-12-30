import Vendor.Whole.Dec30.MassRule.TurnCost
import Vendor.Whole.Nov08.Superradiance

/-!
# What gives a turn its hand: not the stacking, but a rotation about the time axis, and then the mass is its rate

Tom, 2026-12-30: "What sets the turn. Look for what fixes the turn weight: the spin of the document's nodes, or the stacking's hand".

In `TurnCost.lean` coloured light turns to the next colour with the weight `μ` and to the one before with `μ̄`, and two of its three waves have the
mass `√3 · Im μ`. The origin document has two things with a hand: the ABC stacking (§8.1.2, "The Nut and Bolt Proof": three layers make a helix, so one
hand passes and the other jams) and its nodes, extremal holes that all spin the same way about `[111]` (§2.3.8, §2.5.1).

**What the tree had**, used by name: `turn`, `restE`, `wave`, `rest_energies`, `pair_is_dirac` (`TurnCost.lean`); the crystal `Fcc` with `height`, `colour`,
`interval` (`RH.ColourStack`); the horizon's angular velocity `RH.KerrSuperradiance.omegaH` and the band `Superradiant`.

**The stacking gives no hand.**
* **`relabel_keeps`**: exchanging the axes of the cube keeps the crystal, the number of the layer, the letter `A, B, C` of the layer and the interval.
  `mirror_turn`: one of these exchanges takes any turn `a → b` to `b → a`.
* **`crystal_is_fair`**: so a weight that the crystal's own symmetry respects is the same both ways. **`crystal_no_mass`**: and the pair has no mass.

**The odds.** Take a step of any size that keeps each colour wave up to a phase `u_j` (`stepU_wave`).
* `odds_sum`: the odds to go on, to turn one way and to turn the other add to 1. **`odds_bias`**: the two turns' odds differ by
  `(√3/9) ‖u₀ − u₁‖ ‖u₁ − u₂‖ ‖u₂ − u₀‖`. **`fair_odds_iff`**: they agree exactly when two of the three waves turn alike.

**A rotation about the time axis gives the hand.**
* `spinL`: the rotation of the colours, `0, 1, −1` on the three waves (`spin_waves`). **`third_turn`**: a third of a turn of it, `exp(i (2π/3) L)`, carries
  each colour to the next.
* **`every_turn`**: every turn weight is a fair part and a rotation: `turn μ = turn (Re μ) + Ω L`, `Ω = −√3 · Im μ`.
* **`mass_is_rate`**: the waves `1` and `2` are `Ω` above and below their centre, whatever the fair part. **`rate_dirac`**: Dirac's equation with the
  mass `Ω`.
* **`node_rate`**: an extremal hole of mass `M` turns at `1/2M`; **`node_mass`**: with one quantum of spin, `J = M² = 1`, that is half the Planck
  mass. `band_edge`: light of azimuthal number 1 is amplified by the hole exactly below this mass.

**What it teaches.** The mass of the pair is a rate: how fast the colours are carried round the time axis. The fair part of the cost, which has to be put in,
drops out of it. A crystal at rest carries them round neither way. The document's spinning nodes do, all the same way, and they set the hand; but at
their own scale they give half a Planck mass, `10²²` times the electron's.

**Triviality check.** `crystal_is_fair` is one reflection. `every_turn` is the split of a number into its real and imaginary part, and `mass_is_rate` that a
rotation at the rate `Ω` moves the waves of angular momentum `±1` by `±Ω`. `odds_bias` is an identity for three unit numbers. The content is that these
are the hand and the mass of `TurnCost.lean`.

**What is not here.** That the nodes carry the colours round at the horizon's rate: it is put in, no wave is solved on a lattice of holes. `third_turn` fixes the
angular momenta only modulo 3; `0, 1, −1` are the smallest. Nothing here slows the rate from a node's to the electron's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurnHand

open Matrix Finset Complex
open RH.ColourStack RH.MassRule RH.TurnCost
open RH.KerrSuperradiance (omegaH Superradiant)

/-! ### The stacking -/

/-- The axes of the cube exchanged. All six of these keep the time axis `[111]`. -/
def relabel (σ : Equiv.Perm (Fin 3)) (x : Disp) : Disp := x ∘ σ

theorem sum_relabel (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → ℤ) : f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := by
  simpa [Fin.sum_univ_three] using Equiv.sum_comp σ f

/-- **The crystal, its layers, their letters and the interval are kept.** -/
theorem relabel_keeps (σ : Equiv.Perm (Fin 3)) (x : Disp) : (Fcc (relabel σ x) ↔ Fcc x) ∧ height (relabel σ x) = height x ∧
    interval (relabel σ x) = interval x ∧ (Fcc x → colour (relabel σ x) = colour x) := by
  have h1 := sum_relabel σ x
  have h2 := sum_relabel σ fun i => x i ^ 2
  have hf : Fcc (relabel σ x) ↔ Fcc x := by unfold Fcc relabel; simp only [Function.comp_apply]; rw [h1]
  have hh : height (relabel σ x) = height x := by unfold height relabel; simp only [Function.comp_apply]; rw [h1]
  refine ⟨hf, hh, ?_, fun hx => ?_⟩
  · unfold interval relabel; simp only [Function.comp_apply] at h2 ⊢; rw [h1, h2]
  · rw [colour_eq_height (hf.2 hx), colour_eq_height hx, hh]

/-- Every turn has a mirror of the crystal that takes it to the turn back. -/
theorem mirror_turn : ∀ a b : Fin 3, ∃ σ : Equiv.Perm (Fin 3), relabel σ (dir a) = dir b ∧ relabel σ (dir b) = dir a := by decide

/-- **A weight that the crystal's symmetry respects is the same both ways.** -/
theorem crystal_is_fair {W : Disp → Disp → ℂ} (hW : ∀ σ x y, W (relabel σ x) (relabel σ y) = W x y) (a b : Fin 3) :
    W (dir a) (dir b) = W (dir b) (dir a) := by
  obtain ⟨σ, h1, h2⟩ := mirror_turn a b
  rw [← hW σ, h1, h2]

/-- **So the stacking gives the pair no mass.** -/
theorem crystal_no_mass {W : Disp → Disp → ℂ} (hW : ∀ σ x y, W (relabel σ x) (relabel σ y) = W x y) {μ : ℂ}
    (h : ∀ a b, a ≠ b → turn μ a b = W (dir a) (dir b)) : (starRingEnd ℂ) μ = μ ∧ restE μ 1 = restE μ 2 := by
  have e : (starRingEnd ℂ) μ = μ := by
    have h1 := h 0 1 (by decide)
    have h2 := h 1 0 (by decide)
    rw [crystal_is_fair hW 0 1, ← h2] at h1
    simpa [turn] using h1.symm
  exact ⟨e, fair_turns_no_mass e⟩

/-! ### The odds of a step -/

/-- The amplitude to turn `d` colours on, for a step that keeps the colour wave `j` up to the factor `u j`. -/
def amp (u : Fin 3 → ℂ) (d : ℕ) : ℂ := (u 0 + u 1 * om ^ (2 * d) + u 2 * om ^ d) / 3

/-- The step with these amplitudes. -/
def stepU (u : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a b => amp u ((b - a : Fin 3) : ℕ)

/-- The powers of a third root of unity. -/
theorem root_powers {o : ℂ} (hs : 1 + o + o ^ 2 = 0) : o ^ 2 = -1 - o ∧ o ^ 3 = 1 ∧ o ^ 4 = o ∧ o ^ 5 = -1 - o ∧ o ^ 6 = 1 ∧ o ^ 7 = o ∧ o ^ 8 = -1 - o := by
  have h2 : o ^ 2 = -1 - o := by linear_combination hs
  have h3 : o ^ 3 = 1 := by linear_combination (o - 1) * hs
  have h6 : o ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, h3, one_pow]
  refine ⟨h2, h3, ?_, ?_, h6, ?_, ?_⟩
  · linear_combination o * h3
  · linear_combination o ^ 2 * h3 + h2
  · linear_combination o * h6
  · linear_combination o ^ 2 * h6 + h2

theorem stepU_eq (u : Fin 3 → ℂ) : stepU u = !![amp u 0, amp u 1, amp u 2; amp u 2, amp u 0, amp u 1; amp u 1, amp u 2, amp u 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

/-- It keeps each colour wave up to its factor. -/
theorem stepU_wave (u : Fin 3 → ℂ) (j : Fin 3) : stepU u *ᵥ wave j = u j • wave j := by
  obtain ⟨p2, p3, p4, p5, p6, p7, p8⟩ := root_powers om_sum
  rw [stepU_eq, wave_eq]
  ext c
  fin_cases j <;> fin_cases c <;> simp [mulVec, dotProduct, Fin.sum_univ_three, amp] <;> ring_nf <;>
    simp only [p2, p3, p4, p5, p6, p8] <;> ring

/-- The two turns' odds, as one product. -/
theorem odds_identity {u : Fin 3 → ℂ} (hu : ∀ j, ‖u j‖ = 1) :
    ((normSq (amp u 1) - normSq (amp u 2) : ℝ) : ℂ) =
      (om - om ^ 2) / 9 * ((u 0 - u 1) * (u 1 - u 2) * (u 2 - u 0) * ((starRingEnd ℂ) (u 0) * (starRingEnd ℂ) (u 1) * (starRingEnd ℂ) (u 2))) := by
  have hn : ∀ j, u j * (starRingEnd ℂ) (u j) = 1 := fun j => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu j]; norm_num
  have ha := hn 0
  have hb := hn 1
  have hc := hn 2
  have h3 := om_cube
  have c2 : (starRingEnd ℂ) (om ^ 2) = om := by rw [map_pow, om_conj]; linear_combination om * om_cube
  have c4 : (starRingEnd ℂ) (om ^ 4) = om ^ 2 := by rw [map_pow, om_conj]; linear_combination (om ^ 5 + om ^ 2) * om_cube
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj]
  simp only [amp, map_div₀, map_add, map_mul, map_ofNat, mul_one, pow_one, c2, om_conj]
  norm_num only
  rw [c4]
  generalize (starRingEnd ℂ) (u 0) = p' at ha ⊢
  generalize (starRingEnd ℂ) (u 1) = q' at hb ⊢
  generalize (starRingEnd ℂ) (u 2) = r' at hc ⊢
  generalize u 0 = p at ha ⊢
  generalize u 1 = q at hb ⊢
  generalize u 2 = r at hc ⊢
  have key : (p - q) * (q - r) * (r - p) * (p' * q' * r') = p * q' - q * p' + (q * r' - r * q') + (r * p' - p * r') := by
    linear_combination (-(p * r') * (q * q') + p * q' * (r * r') + q * r' * (q * q') - r * q' * (r * r')) * ha +
      (-(p * r') + q * r' - q * p' * (r * r') + r * p' * (r * r')) * hb + (p * q' - r * q' - q * p' + r * p') * hc
  rw [key]
  obtain ⟨p2, p3, p4, p5, p6, p7, p8⟩ := root_powers om_sum
  generalize om = o at p2 p3 p4 p5 p6 p7 p8 ⊢
  ring_nf
  simp only [p2, p3, p4, p5, p6]
  ring

/-- The odds to go on, to turn one way and to turn the other add to 1. -/
theorem odds_sum {u : Fin 3 → ℂ} (hu : ∀ j, ‖u j‖ = 1) : normSq (amp u 0) + normSq (amp u 1) + normSq (amp u 2) = 1 := by
  have hn : ∀ j, u j * (starRingEnd ℂ) (u j) = 1 := fun j => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu j]; norm_num
  have ha := hn 0
  have hb := hn 1
  have hc := hn 2
  have c2 : (starRingEnd ℂ) (om ^ 2) = om := by rw [map_pow, om_conj]; linear_combination om * om_cube
  have c4 : (starRingEnd ℂ) (om ^ 4) = om ^ 2 := by rw [map_pow, om_conj]; linear_combination (om ^ 5 + om ^ 2) * om_cube
  have e : ((normSq (amp u 0) + normSq (amp u 1) + normSq (amp u 2) : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
    simp only [amp, map_div₀, map_add, map_mul, map_ofNat, mul_one, mul_zero, pow_zero, pow_one, c2, om_conj]
    norm_num only
    rw [c4]
    generalize (starRingEnd ℂ) (u 0) = p' at ha ⊢
    generalize (starRingEnd ℂ) (u 1) = q' at hb ⊢
    generalize (starRingEnd ℂ) (u 2) = r' at hc ⊢
    generalize u 0 = p at ha ⊢
    generalize u 1 = q at hb ⊢
    generalize u 2 = r at hc ⊢
    obtain ⟨p2, p3, p4, p5, p6, p7, p8⟩ := root_powers om_sum
    generalize om = o at p2 p3 p4 p5 p6 p7 p8 ⊢
    ring_nf
    simp only [p2, p3, p4, p5, p6]
    linear_combination (1 / 3 : ℂ) * ha + (1 / 3 : ℂ) * hb + (1 / 3 : ℂ) * hc
  exact_mod_cast e

theorem om_sub : om - om ^ 2 = ((√3 : ℝ) : ℂ) * I := by rw [om_sq]; apply Complex.ext <;> simp [om]

/-- **The odds of the two turns differ by the product of the three gaps between the waves' phases.** -/
theorem odds_bias {u : Fin 3 → ℂ} (hu : ∀ j, ‖u j‖ = 1) :
    |normSq (amp u 1) - normSq (amp u 2)| = √3 / 9 * (‖u 0 - u 1‖ * ‖u 1 - u 2‖ * ‖u 2 - u 0‖) := by
  have h := congrArg norm (odds_identity hu)
  rw [Complex.norm_real, Real.norm_eq_abs, om_sub] at h
  rw [h]
  simp only [norm_mul, norm_div, Complex.norm_real, Complex.norm_I, RCLike.norm_conj, hu, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  norm_num

/-- **Light turns either way with the same odds exactly when two of the three waves keep the same phase**: the pair without mass. -/
theorem fair_odds_iff {u : Fin 3 → ℂ} (hu : ∀ j, ‖u j‖ = 1) :
    normSq (amp u 1) = normSq (amp u 2) ↔ u 0 = u 1 ∨ u 1 = u 2 ∨ u 2 = u 0 := by
  have h3 : (√3 / 9 : ℝ) ≠ 0 := by positivity
  rw [← sub_eq_zero, ← abs_eq_zero, odds_bias hu, mul_eq_zero, or_iff_right h3, mul_eq_zero, mul_eq_zero, norm_eq_zero, norm_eq_zero,
    norm_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-! ### A rotation about the time axis -/

/-- The turn weight of a rotation at the rate 1: `−i/√3`. -/
def muL : ℂ := ⟨0, -(1 / √3)⟩

/-- **The rotation of the colours about the time axis.** -/
def spinL : Matrix (Fin 3) (Fin 3) ℂ := turn muL

theorem sq3_inv : √3 * (1 / √3) = 1 := mul_one_div_cancel (by positivity)

theorem energy_zero (μ : ℂ) : energy 0 μ = turn μ := by
  simp [energy]

/-- It is `0, 1, −1` on the three colour waves: their angular momenta. -/
theorem spin_waves : spinL *ᵥ wave 0 = 0 ∧ spinL *ᵥ wave 1 = wave 1 ∧ spinL *ᵥ wave 2 = -wave 2 := by
  have h := fun j => rest_energies muL j
  simp only [energy_zero] at h
  have e0 : restE muL 0 = 0 := by simp [restE_zero, muL]
  have e1 : restE muL 1 = 1 := by rw [restE_one]; simp only [muL]; linarith [sq3_inv]
  have e2 : restE muL 2 = -1 := by rw [restE_two]; simp only [muL]; linarith [sq3_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [spinL, h, e0]; simp
  · rw [spinL, h, e1]; simp
  · rw [spinL, h, e2]; simp

/-- **Every turn weight is a fair part and a rotation about the time axis**, at the rate `Ω = −√3 · Im μ`. -/
theorem every_turn (μ : ℂ) : turn μ = turn (μ.re : ℂ) + ((-(√3 * μ.im) : ℝ) : ℂ) • spinL := by
  have h := sq3_inv
  have e1 : μ = (μ.re : ℂ) + ((-(√3 * μ.im) : ℝ) : ℂ) * muL := by
    apply Complex.ext <;> simp [muL]
    have : √3 * μ.im * (√3)⁻¹ = μ.im := by
      rw [mul_comm (√3) μ.im, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    exact this.symm
  have e2 : (starRingEnd ℂ) μ = (μ.re : ℂ) + ((-(√3 * μ.im) : ℝ) : ℂ) * (starRingEnd ℂ) muL := by
    conv_lhs => rw [e1]
    simp only [map_add, map_mul, conj_ofReal]
  ext a b
  simp only [turn, spinL, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, conj_ofReal]
  split_ifs
  · simp
  · exact e1
  · exact e2

/-- The turn weight with the fair part `f` and the rate `Ω`. -/
def muOf (f Ω : ℝ) : ℂ := ⟨f, -(Ω / √3)⟩

/-- **The mass is the rate**: waves 1 and 2 are `Ω` above and below their centre `−f`, whatever the fair part `f` of the cost is. -/
theorem mass_is_rate (f Ω : ℝ) : restE (muOf f Ω) 1 = -f + Ω ∧ restE (muOf f Ω) 2 = -f - Ω ∧ restE (muOf f Ω) 0 = 2 * f := by
  have h : √3 * (Ω / √3) = Ω := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [restE_one]; simp only [muOf]; linarith
  · rw [restE_two]; simp only [muOf]; linarith
  · rw [restE_zero]; rfl

/-- **Dirac's equation with the rate for its mass.** -/
theorem rate_dirac (κ : Fin 3 → ℝ) (f Ω : ℝ) :
    (pair κ (muOf f Ω) + (f : ℂ) • 1) ^ 2 = ((Ω ^ 2 + ‖mom κ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have h := (pair_is_dirac κ (muOf f Ω)).2
  have e : 3 * (muOf f Ω).im ^ 2 = Ω ^ 2 := by
    simp only [muOf]
    rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [e] at h
  exact h

/-! ### A third of a turn carries each colour to the next -/

/-- The colours carried on by one. -/
def carry : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a b => if b = a + 1 then 1 else 0

/-- The three colour waves as columns. -/
def waves : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 1; 1, om, om ^ 2; 1, om ^ 2, om ^ 4]

def wavesInv : Matrix (Fin 3) (Fin 3) ℂ := (1 / 3 : ℂ) • !![1, 1, 1; 1, om ^ 2, om; 1, om, om ^ 2]

theorem waves_inv : waves * wavesInv = 1 ∧ wavesInv * waves = 1 := by
  obtain ⟨p2, p3, p4, p5, p6, p7, p8⟩ := root_powers om_sum
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [waves, wavesInv, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp only [p2, p3, p4, p5, p6] <;> ring

theorem exp_third : cexp ((2 * Real.pi / 3 : ℝ) * I) = om := by
  have h1 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, h1, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num [om]
  · rw [Complex.exp_ofReal_mul_I_im, h1, Real.sin_pi_sub, Real.sin_pi_div_three]; rfl

/-- **A third of a turn of the rotation carries each colour to the next.** -/
theorem third_turn : NormedSpace.exp (((2 * Real.pi / 3 : ℝ) * I : ℂ) • spinL) = carry := by
  set c : ℂ := (2 * Real.pi / 3 : ℝ) * I
  have hinv : waves⁻¹ = wavesInv := Matrix.inv_eq_right_inv waves_inv.1
  have hunit : IsUnit waves := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse waves_inv.1)
  have hcol : ∀ b : Fin 3, (fun i => waves i b) = wave b := by
    intro b; rw [wave_eq]; ext i; fin_cases b <;> fin_cases i <;> simp [waves] <;> ring
  -- the rotation is diagonal on the waves
  have h1 : spinL * waves = waves * diagonal ![0, 1, -1] := by
    ext a b
    have h : (spinL * waves) a b = (spinL *ᵥ wave b) a := by rw [← hcol b]; rfl
    obtain ⟨s0, s1, s2⟩ := spin_waves
    rw [h, Matrix.mul_diagonal, show waves a b = wave b a from congrFun (hcol b) a]
    fin_cases b
    · simpa using congrFun s0 a
    · simpa using congrFun s1 a
    · simpa using congrFun s2 a
  have hL : spinL = waves * diagonal ![0, 1, -1] * waves⁻¹ := by rw [← h1, hinv, mul_assoc, waves_inv.1, mul_one]
  have hsm : c • spinL = waves * diagonal (fun i => c * (![0, 1, -1] : Fin 3 → ℂ) i) * waves⁻¹ := by
    have e : diagonal (fun i => c * (![0, 1, -1] : Fin 3 → ℂ) i) = c • diagonal (![0, 1, -1] : Fin 3 → ℂ) := by
      rw [← Matrix.diagonal_smul]; rfl
    rw [e, hL, Matrix.mul_smul, Matrix.smul_mul]
  have hc : cexp c = om := exp_third
  have hneg : cexp (-c) = om ^ 2 := by
    have : cexp (-c) * om = 1 := by rw [← hc, ← Complex.exp_add]; simp
    linear_combination om ^ 2 * this - cexp (-c) * om_cube
  have hexp : NormedSpace.exp (fun i => c * (![0, 1, -1] : Fin 3 → ℂ) i) = ![1, om, om ^ 2] := by
    ext i
    rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    fin_cases i
    · simp
    · simpa using hc
    · simpa using hneg
  have h2 : carry * waves = waves * diagonal ![1, om, om ^ 2] := by
    obtain ⟨p2, p3, p4, p5, p6, p7, p8⟩ := root_powers om_sum
    ext a b
    fin_cases a <;> fin_cases b <;> simp [carry, waves, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;>
      simp only [p3, p6]
  rw [hsm, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hexp, ← h2, mul_assoc, hinv, waves_inv.1, mul_one]

/-! ### The nodes -/

/-- **An extremal hole turns at the rate `1/2M`.** -/
theorem node_rate {M : ℝ} (hM : M ≠ 0) : omegaH M M = 1 / (2 * M) := by
  unfold omegaH; field_simp; ring

/-- **The document's node**, extremal with one quantum of spin, `J = M² = 1` in Planck's units: the rate, and so the mass, is `½`. -/
theorem node_mass {M : ℝ} (hM : 0 < M) (hJ : M * M = 1) (f : ℝ) :
    (restE (muOf f (omegaH M M)) 1 - restE (muOf f (omegaH M M)) 2) / 2 = 1 / 2 := by
  have h1 : M = 1 := by nlinarith
  obtain ⟨e1, e2, -⟩ := mass_is_rate f (omegaH M M)
  rw [e1, e2, h1, node_rate one_ne_zero]; norm_num

/-- Light of azimuthal number 1 is amplified by the hole exactly below this mass. -/
theorem band_edge (f Ω ω : ℝ) : Superradiant Ω ω 1 ↔ 0 < ω ∧ ω < (restE (muOf f Ω) 1 - restE (muOf f Ω) 2) / 2 := by
  obtain ⟨e1, e2, -⟩ := mass_is_rate f Ω
  rw [e1, e2, Superradiant]
  have : (-f + Ω - (-f - Ω)) / 2 = Ω := by ring
  rw [this]; simp

/-- Nodes that spin the other way give the pair the other sign. -/
theorem other_spin (f Ω : ℝ) : restE (muOf f (-Ω)) 1 = restE (muOf f Ω) 2 ∧ restE (muOf f (-Ω)) 2 = restE (muOf f Ω) 1 := by
  obtain ⟨a1, a2, -⟩ := mass_is_rate f Ω
  obtain ⟨b1, b2, -⟩ := mass_is_rate f (-Ω)
  rw [a1, a2, b1, b2]; constructor <;> ring

end RH.TurnHand
