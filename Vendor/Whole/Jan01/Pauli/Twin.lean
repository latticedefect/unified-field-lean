import Vendor.Whole.Jan01.Pauli.Sheets
import Vendor.Whole.Dec28.GhostField.GhostField
import Vendor.Whole.Dec31.ThesisCh10.Action
import Vendor.Whole.Dec31.AlphaNetwork.FromNetwork

/-!
# A field and its negative twin: light cannot feel the pair, and each of the two alone is shifted

**In plain words.** `Sheets.lean` left one objection to the vacuum's shift `α²`: if gravity's field meets light, its determinant enters the equation for `α` and spoils it. Here is a way round it, and it is exact.
Give gravity's field, with the kernel `B`, a twin with the kernel `−B`, and let both step to light in the same way. Then the determinant of the three together is light's own times `det B · det (−B)`, whatever light's kernel is and whatever a step costs (**`trio_det`**). The reason is short: light meets only the sum of the two fields, and the equation of their difference says that the sum is zero.
The pair is Bateman and Turok's host and ghost (`RH.GhostField`): in the sum `Ω` and the difference `Υ` its form is `Ω · B Υ` (`pair_form`), which for `B = 1` is half of `RH.GhostField.krein`, and the ghost parity `RH.GhostField.kappa` turns the sign of the twin and of nothing else (`pair_is_krein`).

* **`added_const`, `alpha_kept`**: in chapter 10's action (`RH.ThesisCh10.Action.gammaEff`) what the pair adds is the number `log 729`, the same for every `z`. So the saddle is where it was: the number that `RH.AlphaNetwork.alpha_from_network` gives.
* **`alone_det`**: integrate out the twin and light, and gravity's field alone has a kernel whose determinant is `(det B)² / det (B + P K⁻¹ Q)`. It is shifted.
* **`host_mass_limit`**: if the electron's mass is read from that field alone, with a step to light that costs `u` and has a turn, it is `(1 + 6u² + …)` times the thesis's. That is the share `Vacuum.lean` finds for a shift `s = u²` (`vacMass_slope`). **`twin_mass_limit`**: read from the twin it is `(1 − 6u² + …)`. **`sheet_mass_limit`**: the two sheets of `Sheets.lean`, without a twin, give `1 + 6u² + …` as well, so to this order the way `α` is protected does not matter.

**What is put in by hand.** Chapter 10's light anticommutes (its §10.1.1b: one complex Grassmann multiplet), and a field that gives `1/|det B|` commutes, so the one cannot step to the other at the price of a number. Gravity's field therefore steps to a commuting copy of light, and an anticommuting copy has to stand beside it to take that copy's determinant away (this is the second term of `added`). So four fields are added to the chapter's action: gravity's, its twin, and the two copies. Nothing in the chapter asks for them. That a step costs `u = α` and carries a turn, and that the mass is read from the field and not from its twin, are put in as well.

**Numbers, not theorems** (2027-01-01). With `u = α`, Newton's constant is `6.67444 · 10⁻¹¹` read from the field, `+0.9` errors of the measured `6.67430(15)`, and `6.66599`, `−55`, read from the twin. `1/α` stays `137.0359991770`; without the twin it is `137.0347377`.

**What it teaches.** The objection is gone: a field can shift the electron's mass by `α²` and leave `α` exactly alone. But the protection works for every cost of a step, so it is no evidence that the cost is `α`. Here `α²` is allowed and not derived. `Moving.lean` gets it with nothing added by hand: there the twin is the same wave backward in time, and the cost is light's own.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Matrix Filter Topology Real RH.Thesis.Framework.Brandt

section pair
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (B : Matrix n n ℝ) (P : Matrix n m ℝ) (Q : Matrix m n ℝ) (K : Matrix m m ℝ)

/-- **Three fields**: one with the kernel `B`, its twin with `−B`, and light with `K`. Both step to light by `P` and back by `Q`. -/
def trio : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ := fromBlocks B (fromCols 0 P) (fromRows 0 Q) (fromBlocks (-B) P Q K)

/-- **Light cannot feel the pair**: the determinant of the three is light's own times a number that knows nothing of light or of the steps. -/
theorem trio_det : (trio B P Q K).det = B.det * ((-B).det * K.det) := by
  have e : trio B P Q K = fromBlocks 1 (fromCols 1 0) 0 1 * fromBlocks B 0 (fromRows 0 Q) (fromBlocks (-B) P 0 K) * fromBlocks 1 (fromCols 1 0) 0 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply, trio]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromRows_mul_fromCols, mul_fromCols]
    congr 1
    · ext i (j | j) <;> simp
    · ext (i | i) (j | j) <;> simp
  rw [e, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁]
  simp

/-- **The kernel of the field alone**, its twin and light integrated out. -/
def alone : Matrix n n ℝ := B - (fromCols 0 P : Matrix n (n ⊕ m) ℝ) * (fromBlocks (-B) P Q K)⁻¹ * (fromRows 0 Q : Matrix (n ⊕ m) n ℝ)

/-- **The field alone is shifted**: its determinant times the one with the shift `P K⁻¹ Q` is the square of the old one. -/
theorem alone_det (hK : IsUnit K.det) (hX : IsUnit (B + P * K⁻¹ * Q).det) : (alone B P Q K).det * (B + P * K⁻¹ * Q).det = B.det ^ 2 := by
  have iK := invertibleOfIsUnitDet _ hK
  have hR : (fromBlocks (-B) P Q K).det = K.det * (-(B + P * K⁻¹ * Q)).det := by
    rw [det_fromBlocks₂₂, ← invOf_eq_nonsing_inv, neg_add]; rfl
  have uR : IsUnit (fromBlocks (-B) P Q K).det := by
    rw [hR, det_neg]; exact hK.mul (((isUnit_neg_one).pow _).mul hX)
  have iR := invertibleOfIsUnitDet _ uR
  have h := trio_det B P Q K
  rw [trio, det_fromBlocks₂₂, invOf_eq_nonsing_inv, hR, det_neg, det_neg] at h
  have k0 : K.det ≠ 0 := hK.ne_zero
  have s0 : (-1 : ℝ) ^ Fintype.card n ≠ 0 := pow_ne_zero _ (by norm_num)
  refine mul_left_cancel₀ (mul_ne_zero k0 s0) ?_
  rw [alone]
  linear_combination h

/-- **The pair in its sum and its difference.** If `B` is balanced by the weights `w`, the form of the field less the form of its twin is the sum against `B` times the difference. -/
theorem pair_form (w : n → ℝ) (hw : ∀ i j, w i * B i j = w j * B j i) (h g : n → ℝ) :
    ∑ i, w i * (h i * (B *ᵥ h) i) - ∑ i, w i * (g i * (B *ᵥ g) i) = ∑ i, w i * ((h + g) i * (B *ᵥ (h - g)) i) := by
  have c : ∑ i, w i * (h i * (B *ᵥ g) i) = ∑ i, w i * (g i * (B *ᵥ h) i) := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linear_combination (h j * g i) * hw j i
  have e : ∀ i, w i * ((h + g) i * (B *ᵥ (h - g)) i) = w i * (h i * (B *ᵥ h) i) - w i * (h i * (B *ᵥ g) i) + w i * (g i * (B *ᵥ h) i) - w i * (g i * (B *ᵥ g) i) := fun i => by
    rw [mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [c]; ring

end pair

/-- The vacuum's network at 167 is balanced by the weights of its places, so `pair_form` holds for it. -/
theorem vacuum_pair_form (h g : Fin 15 → ℝ) :
    ∑ i, (place i : ℝ) * (h i * (vac *ᵥ h) i) - ∑ i, (place i : ℝ) * (g i * (vac *ᵥ g) i) = ∑ i, (place i : ℝ) * ((h + g) i * (vac *ᵥ (h - g)) i) :=
  pair_form vac _ (fun i j => by
    have := congrArg (fun q : ℚ => (q : ℝ)) (place_balance i j)
    simpa [vac] using this) h g

/-- **The pair is Bateman and Turok's host and ghost**: in the sum and the difference the form is the tree's Krein form, and the ghost parity turns the sign of the twin. -/
theorem pair_is_krein {k : ℕ} (h g : Fin k → ℝ) :
    RH.GhostField.krein k (h + g, h - g) = 2 * (∑ i, h i ^ 2 - ∑ i, g i ^ 2) ∧ RH.GhostField.kappa (h + g, h - g) = (h + -g, h - -g) := by
  constructor
  · rw [RH.GhostField.krein, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by show (h i + g i) * (h i - g i) = _; ring
  · rw [RH.GhostField.kappa, sub_neg_eq_add, ← sub_eq_add_neg]

/-! ## Chapter 10's action does not feel it -/

/-- Light's kernel in chapter 10: `1 − B/z`. -/
def light (z : ℝ) : Matrix (Fin 15) (Fin 15) ℝ := 1 - z⁻¹ • vac

/-- **What the added fields put into the action**: the determinant of gravity's field, its twin and a commuting copy of light, and against it that of an anticommuting copy of light. A step costs `1/z` and carries a turn. -/
def added (z : ℝ) : ℝ := Real.log |(trio vac (-z⁻¹ • 1) (z⁻¹ • 1) (light z)).det| - Real.log |(light z).det|

theorem light_det_ne {z : ℝ} (hz : 3 < z) : (light z).det ≠ 0 := by
  have h0 : 0 < z := by linarith
  exact RH.ThesisCh10.Action.wilson_det (inv_nonneg.2 h0.le) (by rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hz)

/-- **It is a number**: the added fields give `log 729` at every `z`. -/
theorem added_const {z : ℝ} (hz : 3 < z) : added z = Real.log 729 := by
  have n : (-vac).det = 27 := by rw [det_neg, vac_det, Fintype.card_fin]; norm_num
  rw [added, trio_det, n, vac_det, show (-27 : ℝ) * (27 * (light z).det) = -729 * (light z).det by ring, abs_mul, Real.log_mul (by norm_num) (abs_pos.2 (light_det_ne hz)).ne']
  norm_num

/-- Chapter 10's action with the number `c` in front of the logarithm, and the added fields. -/
def fullAction (c z : ℝ) : ℝ := z - c * Real.log z - Real.log (light z).det + added z

/-- With `c = 137` it is the chapter's action plus a number. -/
theorem full_is_gamma {z : ℝ} (hz : 3 < z) (c : ℝ) : fullAction c z = -RH.ThesisCh10.Action.gammaEff z + (137 - c) * Real.log z + Real.log 729 := by
  have h : Real.log (light z).det = _ := RH.ThesisCh10.Action.log_det_one_sub hz
  rw [fullAction, added_const hz, h, RH.ThesisCh10.Action.neg_gammaEff hz]; ring

/-- **The saddle is the chapter's**: the slope vanishes exactly where `z = c + Tr [B (z − B)⁻¹]`. -/
theorem full_deriv {z : ℝ} (hz : 3 < z) (c : ℝ) : z * deriv (fullAction c) z = z - c - RH.DressedLight.steps z := by
  have z0 : z ≠ 0 := by linarith
  have e : fullAction c =ᶠ[𝓝 z] fun y => -RH.ThesisCh10.Action.gammaEff y + (137 - c) * Real.log y + Real.log 729 :=
    (lt_mem_nhds hz).mono fun y hy => full_is_gamma hy c
  have d := (((RH.ThesisCh10.Action.hasDerivAt_gammaEff hz).neg.add ((Real.hasDerivAt_log z0).const_mul (137 - c))).add_const (Real.log 729))
  have h := (d.congr_of_eventuallyEq e).deriv
  rw [h]
  have s := RH.ThesisCh10.Action.saddle_identity hz
  have i : z * z⁻¹ = 1 := mul_inv_cancel₀ z0
  linear_combination -s + (137 - c) * i

/-- **`α` is kept, exactly.** With gravity's field and its twin in the action, the one saddle above the photon is the number the network gives (`RH.AlphaNetwork.alpha_from_network`). -/
theorem alpha_kept : ∃ β : ℝ, 3 < β ∧ deriv (fullAction (137 + RH.AlphaNetwork.deltaNet)) β = 0 ∧
    (∀ y : ℝ, 3 < y → deriv (fullAction (137 + RH.AlphaNetwork.deltaNet)) y = 0 → y = β) ∧
    (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 := by
  obtain ⟨β, h3, hβ, hu, lo, hi, -⟩ := RH.AlphaNetwork.alpha_from_network
  have t : ∀ y : ℝ, 3 < y → (RH.GapSurvival.BR * (y • (1 : Matrix (Fin 15) (Fin 15) ℝ) - RH.GapSurvival.BR)⁻¹).trace = RH.DressedLight.steps y := fun y hy =>
    RH.GapSurvival.trace_resolvent_of_diag _ _ _ _ RH.GapSurvival.Q_mul_P RH.GapSurvival.B167_diag _ fun i => (sub_pos.1 (RH.ThesisCh10.Action.sub_pos_of_three hy i)).ne
  have c : ((RH.AlphaDigits.NB6 - RH.AlphaDigits.bFrust : ℤ) : ℝ) = 137 := by rw [RH.AlphaDigits.NB6_eq, RH.AlphaDigits.bFrust_eq]; norm_num
  have iff : ∀ y : ℝ, 3 < y → (deriv (fullAction (137 + RH.AlphaNetwork.deltaNet)) y = 0 ↔ y = ((RH.AlphaDigits.NB6 - RH.AlphaDigits.bFrust : ℤ) : ℝ) + (RH.GapSurvival.BR * (y • (1 : Matrix (Fin 15) (Fin 15) ℝ) - RH.GapSurvival.BR)⁻¹).trace + RH.AlphaNetwork.deltaNet) := fun y hy => by
    have y0 : y ≠ 0 := by linarith
    have d := full_deriv hy (137 + RH.AlphaNetwork.deltaNet)
    rw [t y hy, c]
    constructor
    · intro h; rw [h, mul_zero] at d; linarith
    · intro h
      refine (mul_eq_zero.1 (d.trans ?_)).resolve_left y0
      linarith
  exact ⟨β, h3, (iff β h3).2 hβ, fun y hy h => hu y hy ((iff y hy).1 h), lo, hi⟩

/-! ## The electron's mass does -/

/-- How a determinant near `1` answers a small matrix of the second order. -/
theorem det_square_limit {n : Type*} [Fintype n] [DecidableEq n] {M : ℝ → Matrix n n ℝ} (hM : ContinuousAt M 0) :
    Tendsto (fun u : ℝ => ((1 + u ^ 2 • M u).det - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (M 0).trace) := by
  let F : (n → n → ℝ) → ℝ := fun N => (1 + Matrix.of N).det
  have dF : DifferentiableAt ℝ F 0 := by
    have : F = fun N => ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℤ) • ∏ i, ((1 : Matrix n n ℝ) (σ i) i + N (σ i) i) := by
      funext N; simp only [F, det_apply, Matrix.add_apply, Matrix.of_apply]; rfl
    rw [this]
    fun_prop
  have hF := dF.hasFDerivAt
  have tr : ∀ N : n → n → ℝ, fderiv ℝ F 0 N = (Matrix.of N).trace := fun N => by
    have a : HasDerivAt (fun s : ℝ => F (s • N)) (fderiv ℝ F 0 N) 0 := by
      have l : HasDerivAt (fun s : ℝ => s • N) N 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const N
      have z : (fun s : ℝ => s • N) 0 = 0 := zero_smul _ _
      exact (z ▸ hF : HasFDerivAt F (fderiv ℝ F 0) ((fun s : ℝ => s • N) 0)).comp_hasDerivAt 0 l
    have b : HasDerivAt (fun s : ℝ => F (s • N)) (Matrix.of N).trace 0 := by
      let p := (det (1 + (Polynomial.X : Polynomial ℝ) • (Matrix.of N).map Polynomial.C)).divX.divX
      have e : (fun s : ℝ => F (s • N)) = fun s => 1 + (Matrix.of N).trace * s + p.eval s * s ^ 2 := funext fun s => Matrix.det_one_add_smul s (Matrix.of N)
      rw [e]
      exact ((((hasDerivAt_id' (0 : ℝ)).const_mul _).const_add 1).add ((p.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ)))).congr_deriv (by norm_num)
    exact a.unique b
  have sq : Tendsto (fun u : ℝ => u ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => u ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hM' : Tendsto (fun u => (M u : n → n → ℝ)) (𝓝[≠] 0) (𝓝 (M 0)) := hM.tendsto.mono_left nhdsWithin_le_nhds
  have dl : Tendsto (fun u : ℝ => u ^ 2 • (M u : n → n → ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    have := sq.smul hM'; rwa [zero_smul] at this
  have cd : Tendsto (fun u : ℝ => (u ^ 2)⁻¹ • (u ^ 2 • (M u : n → n → ℝ))) (𝓝[≠] 0) (𝓝 (M 0)) := by
    refine hM'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hu), one_smul]
  have h := hF.hasFDerivWithinAt.lim (s := Set.univ) dl (Eventually.of_forall fun _ => Set.mem_univ _) cd
  rw [show fderiv ℝ F 0 (M 0) = (M 0).trace from tr (M 0)] at h
  refine h.congr fun u => ?_
  have f0 : F 0 = 1 := by show (1 + Matrix.of (0 : n → n → ℝ)).det = 1; rw [show (Matrix.of (0 : n → n → ℝ)) = 0 from rfl, add_zero, det_one]
  show (u ^ 2)⁻¹ • ((1 + ((0 : Matrix n n ℝ) + u ^ 2 • M u)).det - F 0) = _
  rw [zero_add, f0, smul_eq_mul, div_eq_inv_mul]

/-- **The electron's mass** when the vacuum's network is replaced by the kernel `M`: its own mass at 197 over the root of the determinant, 107 golden steps below Planck's. -/
def kernelMass (G : ℝ) (M : Matrix (Fin 15) (Fin 15) ℝ) : ℝ := (goldenRatio ^ 107)⁻¹ * (5 / √|M.det|) / √G

theorem kernelMass_shift (G s : ℝ) : kernelMass G (vac + s • 1) = vacMass G s := rfl

theorem kernelMass_vac (G : ℝ) : kernelMass G vac = rungMass G := by
  rw [← vacMass_zero, vacMass, kernelMass, zero_smul, add_zero]

/-- If the determinant's size is `27 (1 + t u² + …)`, the mass is `1 − t u²/2 + …` times the thesis's. -/
theorem mass_limit {M : ℝ → Matrix (Fin 15) (Fin 15) ℝ} {q : ℝ → ℝ} {t : ℝ} (hq : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |(M u).det| = 27 * q u)
    (ht : Tendsto (fun u => (q u - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 t)) (G : ℝ) :
    Tendsto (fun u => (kernelMass G (M u) - rungMass G) / u ^ 2) (𝓝[≠] 0) (𝓝 (-(t / 2) * rungMass G)) := by
  have sq : Tendsto (fun u : ℝ => u ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => u ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have q1 : Tendsto q (𝓝[≠] 0) (𝓝 1) := by
    have h := (ht.mul sq).add_const 1
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hu), sub_add_cancel]
  have r1 : Tendsto (fun u => √(q u)) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp q1; rwa [Real.sqrt_one] at this
  have l : Tendsto (fun u => -((q u - 1) / u ^ 2) / (√(q u) * (1 + √(q u))) * rungMass G) (𝓝[≠] 0) (𝓝 (-t / (1 * (1 + 1)) * rungMass G)) :=
    ((ht.neg.div (r1.mul (r1.const_add 1)) (by norm_num))).mul_const _
  rw [show -(t / 2) = -t / (1 * (1 + 1)) by ring]
  refine l.congr' ?_
  filter_upwards [hq, q1.eventually (lt_mem_nhds one_pos)] with u h1 h2
  have s0 : 0 < √(q u) := Real.sqrt_pos.2 h2
  have ss : √(q u) ^ 2 = q u := Real.sq_sqrt h2.le
  have m : kernelMass G (M u) = rungMass G / √(q u) := by
    rw [← kernelMass_vac, kernelMass, kernelMass, h1, vac_det, Real.sqrt_mul (by norm_num), show |(-27 : ℝ)| = 27 by norm_num]
    field_simp
  rw [m]
  have e : rungMass G / √(q u) - rungMass G = -(q u - 1) / (√(q u) * (1 + √(q u))) * rungMass G := by
    have : 1 + √(q u) ≠ 0 := by positivity
    field_simp
    linear_combination (-rungMass G) * ss
  rw [e]; ring

/-- One way to light and back, over the vacuum. -/
def roundTrip (u : ℝ) : Matrix (Fin 15) (Fin 15) ℝ := vac⁻¹ * (1 - u • vac)⁻¹

theorem roundTrip_zero : (roundTrip 0).trace = -12 := by
  rw [roundTrip, zero_smul, sub_zero, inv_one, Matrix.mul_one, vacuum_trace]

theorem light_near : ∀ᶠ u in 𝓝 (0 : ℝ), (1 - u • vac).det ≠ 0 := by
  have c : Continuous fun u : ℝ => (1 - u • vac).det := by fun_prop
  refine c.continuousAt.eventually_ne ?_
  rw [zero_smul, sub_zero, det_one]; exact one_ne_zero

theorem roundTrip_continuous : ContinuousAt roundTrip 0 := by
  have a : Continuous fun u : ℝ => (1 - u • vac).adjugate := by fun_prop
  have c : Continuous fun u : ℝ => (1 - u • vac).det := by fun_prop
  have d0 : (1 - (0 : ℝ) • vac).det ≠ 0 := by rw [zero_smul, sub_zero, det_one]; exact one_ne_zero
  have e : roundTrip = fun u => vac⁻¹ * (((1 - u • vac).det)⁻¹ • (1 - u • vac).adjugate) := funext fun u => by
    rw [roundTrip]; congr 1; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact continuousAt_const.mul ((c.continuousAt.inv₀ d0).smul a.continuousAt)

/-- The vacuum's network with the shift `c` times light. -/
theorem shifted (c u : ℝ) : vac + c • (1 - u • vac)⁻¹ = vac * (1 + c • roundTrip u) := by
  have h : IsUnit vac.det := by rw [vac_det]; norm_num
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, roundTrip, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.one_mul]

theorem steps_cost (u : ℝ) : (-u • (1 : Matrix (Fin 15) (Fin 15) ℝ)) * (1 - u • vac)⁻¹ * (u • 1) = -(u ^ 2) • (1 - u • vac)⁻¹ := by
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; congr 1; ring

theorem plus_limit : Tendsto (fun u : ℝ => ((1 + u ^ 2 • roundTrip u).det - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (-12)) := by
  have := det_square_limit roundTrip_continuous; rwa [roundTrip_zero] at this

theorem minus_limit : Tendsto (fun u : ℝ => ((1 + -(u ^ 2) • roundTrip u).det - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 12) := by
  have h := det_square_limit roundTrip_continuous.neg
  rw [Pi.neg_apply, Matrix.trace_neg, roundTrip_zero, neg_neg] at h
  refine h.congr fun u => ?_
  rw [Pi.neg_apply, smul_neg, neg_smul]

/-- What is near `1` to second order stays away from nought, and its inverse answers with the other sign. -/
theorem inv_limit {D : ℝ → ℝ} {t : ℝ} (h : Tendsto (fun u => (D u - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 t)) :
    (∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < D u) ∧ Tendsto (fun u => ((D u)⁻¹ - 1) / u ^ 2) (𝓝[≠] 0) (𝓝 (-t)) := by
  have sq : Tendsto (fun u : ℝ => u ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => u ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have d1 : Tendsto D (𝓝[≠] 0) (𝓝 1) := by
    have h := (h.mul sq).add_const 1
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hu), sub_add_cancel]
  have pos := d1.eventually (lt_mem_nhds one_pos)
  refine ⟨pos, ?_⟩
  have l := h.neg.div d1 one_ne_zero
  rw [div_one] at l
  refine l.congr' ?_
  filter_upwards [pos] with u hu
  have : D u ≠ 0 := hu.ne'
  show -((D u - 1) / u ^ 2) / D u = _
  field_simp
  ring

/-- **The two sheets of `Sheets.lean`**: the mass is `1 + 6u² + …` times the thesis's. -/
theorem sheet_mass_limit (G : ℝ) : Tendsto (fun u : ℝ => (kernelMass G (vac + u ^ 2 • (1 - u • vac)⁻¹) - rungMass G) / u ^ 2) (𝓝[≠] 0) (𝓝 (6 * rungMass G)) := by
  have h := mass_limit (M := fun u => vac + u ^ 2 • (1 - u • vac)⁻¹) ?_ plus_limit G
  · rwa [show -((-12 : ℝ) / 2) = 6 by norm_num] at h
  · filter_upwards [(inv_limit plus_limit).1] with u hu
    rw [shifted, det_mul, vac_det, abs_mul, abs_of_pos hu]; norm_num

/-- **Gravity's field beside its twin**: read from the field, with a step to light that costs `u` and has a turn, the electron's mass is `1 + 6u² + …` times the thesis's, although `α` feels nothing. -/
theorem host_mass_limit (G : ℝ) : Tendsto (fun u : ℝ => (kernelMass G (alone vac (-u • 1) (u • 1) (1 - u • vac)) - rungMass G) / u ^ 2) (𝓝[≠] 0) (𝓝 (6 * rungMass G)) := by
  obtain ⟨pos, l⟩ := inv_limit minus_limit
  have h := mass_limit (M := fun u => alone vac (-u • 1) (u • 1) (1 - u • vac)) ?_ l G
  · rwa [show -(-(12 : ℝ) / 2) = 6 by norm_num] at h
  · filter_upwards [pos, light_near.filter_mono nhdsWithin_le_nhds] with u hu hl
    have x : (vac + (-u • 1) * (1 - u • vac)⁻¹ * (u • 1)).det = -27 * (1 + -(u ^ 2) • roundTrip u).det := by
      rw [steps_cost, shifted, det_mul, vac_det]
    have a := alone_det vac (-u • 1) (u • 1) (1 - u • vac) (isUnit_iff_ne_zero.2 hl) (isUnit_iff_ne_zero.2 (by rw [x]; exact mul_ne_zero (by norm_num) hu.ne'))
    rw [x, vac_det] at a
    have e : (alone vac (-u • 1) (u • 1) (1 - u • vac)).det = -(27 * (1 + -(u ^ 2) • roundTrip u).det⁻¹) := by
      have := hu.ne'
      field_simp
      linear_combination (-1 / 27 : ℝ) * a
    rw [e, abs_neg, abs_of_pos (by positivity)]

/-- **Read from the twin** the mass moves the other way. -/
theorem twin_mass_limit (G : ℝ) : Tendsto (fun u : ℝ => (kernelMass G (alone (-vac) (-u • 1) (u • 1) (1 - u • vac)) - rungMass G) / u ^ 2) (𝓝[≠] 0) (𝓝 (-6 * rungMass G)) := by
  obtain ⟨pos, l⟩ := inv_limit plus_limit
  have h := mass_limit (M := fun u => alone (-vac) (-u • 1) (u • 1) (1 - u • vac)) ?_ l G
  · rwa [show -(-(-12 : ℝ) / 2) = -6 by norm_num] at h
  · filter_upwards [pos, light_near.filter_mono nhdsWithin_le_nhds] with u hu hl
    have n : (-vac).det = 27 := by rw [det_neg, vac_det, Fintype.card_fin]; norm_num
    have x : (-vac + (-u • 1) * (1 - u • vac)⁻¹ * (u • 1)).det = 27 * (1 + u ^ 2 • roundTrip u).det := by
      rw [steps_cost, neg_smul, ← neg_add, shifted, ← Matrix.neg_mul, det_mul, n]
    have a := alone_det (-vac) (-u • 1) (u • 1) (1 - u • vac) (isUnit_iff_ne_zero.2 hl) (isUnit_iff_ne_zero.2 (by rw [x]; exact mul_ne_zero (by norm_num) hu.ne'))
    rw [x, n] at a
    have e : (alone (-vac) (-u • 1) (u • 1) (1 - u • vac)).det = 27 * (1 + u ^ 2 • roundTrip u).det⁻¹ := by
      have := hu.ne'
      field_simp
      linear_combination (1 / 27 : ℝ) * a
    rw [e, abs_of_pos (by positivity)]

end RH.Pauli

#print axioms RH.Pauli.trio_det
#print axioms RH.Pauli.alone_det
#print axioms RH.Pauli.vacuum_pair_form
#print axioms RH.Pauli.pair_is_krein
#print axioms RH.Pauli.added_const
#print axioms RH.Pauli.alpha_kept
#print axioms RH.Pauli.sheet_mass_limit
#print axioms RH.Pauli.host_mass_limit
#print axioms RH.Pauli.twin_mass_limit
