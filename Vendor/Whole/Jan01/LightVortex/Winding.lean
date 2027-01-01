import Vendor.Whole.Jan01.LightVortex.Twist
import Vendor.Whole.Dec29.EraKnot.EraKnot
import Vendor.Whole.Dec31.ThesisCh7.Braid
import Vendor.Whole.Dec24.ThetaEveryRank.Hecke

/-!
# Winding: what turns the light of a rung, and what gives a spinor its sign

Tom, 2027-01-01, after the twisted photon and its three levels: "check out winding". His documents: "winding numbers are integers" and charge, spin and mass from them (`docs/DERIVATION_CHAIN_CLEAN.md` §3.0.7, §3.0.8, §4.1.3); the three strands of a braid as the colours and its central twist as charge and spin (thesis ch. 7, §7.2.9).

**What the tree had**, used by name: the discriminant runs round zero a whole number of times along a closed cycle of the billiard near the bang, `a₀ − a₁ + …` of its eras (`RH.EraKnot.era_knot`, `turns_Pm`), and that number is the linking with the trefoil knot (`RH.GhysLink.turns_eq_linking`); the character of `η²` (`RH.ThesisCh6.EtaCharacter`); the braid group on three strands and its map to the modular group (`RH.ThesisCh7.Braid`). The three were not joined to each other.

**1. The light of a rung feels winding, in thirds.** `Twist.lean` turned it by the one motion `τ ↦ τ + 1`.
* **`light_moves`**: every motion `γ` of the modular group multiplies the light on an even self-dual lattice of `8k` dimensions by the number `χ(γ)^(−4k)`, `χ` the character of `η²`.
* **`winding_is_character`**: a matrix that turns the discriminant `w` times has `χ = ζ₁₂^w`.
* **`light_round`**, **`light_round_eras`**: so once round a cycle the light on the rung `k` is multiplied by `ω^(2kw)`, `w` the winding of the discriminant. **`round_closes`**: it comes back exactly if `3 ∣ kw`. At 24 always; at 8 and 16 only when three divides the winding.

**2. The light of a rung does not feel the central twist.**
* `crossing_phase`: each crossing of two strands is one winding. **`light_blind_to_twist`**: the full twist of the three strands, where every strand is back in its place, gives `η²` the sign `−1` and the light on every rung nothing.

**3. The winding of a round of cells.**
* **`winding_sign`**: a round that winds `w` times gives a spinor the sign `(−1)^w`. `round_winding`: light's 429 cells wind three times, once for each colour. So the sign `−1` of `one_round_flips` is there because the number of colours is odd. A round of `N` cells winds a whole number of times exactly if `143 ∣ N`: 428 does not.
* **`pair_closes`**: 428 and 430 cells have opposite masses, and together they are two closed rounds of light.

**What it teaches.** The colour and the spin are two parts of one winding. Modulo three it is the colour phase, which the light of the rungs 8 and 16 feels. Modulo two it is the spinor's sign, and the light of a rung never feels that. So the twist of the electron cannot come from light on an even self-dual lattice alone: it has to be put beside it, as a spinor.

**What does not come out.** An electric charge. The winding of the electron's own round is not a whole number, and a charge is; what is whole is the number of cells that it is short. That the sign of the mass tells the electron from the positron is a reading.

**Triviality check.** `light_moves` is that a theta series is a modular form of weight `4k`, over `η^(8k)`. `winding_sign` is `e^(iπw)`. The content is that the whole number of the cycles near the bang, the braid's crossings and the rungs' phase are one character.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open RH.TurnCost Real
open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.WittSixteen.RankN RH.ThetaEveryRank
open RH.ThesisCh6.EtaCharacter RH.EraKnot RH.GravityLaw.ClassicalLimit RH.BilliardBound RH.GravityLaw.GaussErgodic
open scoped MatrixGroups ModularForm Matrix

/-! ## 1. Every motion of the modular group -/

theorem eta2_moves (γ : SL(2, ℤ)) (τ : UpperHalfPlane) : eta2 (γ • τ) = etaChar γ * UpperHalfPlane.denom γ τ * eta2 τ := by
  have h := congrFun (chiVal_spec γ) τ
  have hd : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [ModularForm.SL_slash_apply] at h
  simp only [Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_one] at h
  have h' : eta2 (γ • τ) = chiVal γ * eta2 τ * UpperHalfPlane.denom γ τ := by
    rw [← h, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  rw [h']; show _ = chiVal γ * _ * _; ring

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Every motion of the modular group multiplies the light on a rung by a number**: the character of `η²`, to the power `−4k`. -/
theorem light_moves {k : ℕ} (hn : n = 8 * k) (hE : EvenNormSq L) (hU : Unimodular L) (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    lightZ L (γ • τ : UpperHalfPlane) = ((etaChar γ) ^ (4 * k))⁻¹ * lightZ L τ := by
  obtain ⟨f, hf, -⟩ := hecke_submodule L hE hU (w := 4 * (k : ℤ)) (by rw [hn]; push_cast; ring)
  have h1 : thetaSeries L (γ • τ : UpperHalfPlane) = UpperHalfPlane.denom γ τ ^ (4 * k) * thetaSeries L τ := by
    rw [← hf, ← hf]
    have h := SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) f (γ := (γ : GL (Fin 2) ℝ)) ⟨γ, rfl⟩ τ
    have e : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ (4 * (k : ℤ)) = UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ ^ (4 * k) := by rw [← zpow_natCast]; congr 1
    rw [e] at h
    exact h
  have h2 : ∀ z : UpperHalfPlane, ModularForm.eta z ^ n = eta2 z ^ (4 * k) := fun z => by rw [eta2, ← pow_mul, hn]; congr 1; ring
  have hd : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [lightZ, lightZ, h1, h2, h2, eta2_moves, mul_pow, mul_pow]
  have := etaChar_ne_zero γ
  have := eta2_ne_zero τ
  field_simp

/-! ## 2. The braids -/

theorem zeta12_twelve : zeta12 ^ 12 = 1 := by rw [show 12 = 6 * 2 from rfl, pow_mul, zeta12_pow_six]; norm_num

theorem zeta12_four : zeta12 ^ 4 = om := by
  rw [← RH.TurnHand.exp_third, zeta12, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- The character of `η²` on the two crossings of the braid group is one winding each. -/
theorem crossing_phase (i : Fin 2) : etaChar (RH.ThesisCh7.Braid.toSL2 (PresentedGroup.of i)) = zeta12 := by
  have hT : RH.ThesisCh7.Braid.tA = ModularGroup.T := by ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hA : etaChar RH.ThesisCh7.Braid.tA = zeta12 := by rw [hT, etaChar_T]
  have hc := congrArg etaChar RH.ThesisCh7.Braid.images_braid
  simp only [map_mul, hA] at hc
  have z0 : zeta12 ≠ 0 := Complex.exp_ne_zero _
  have b0 := etaChar_ne_zero RH.ThesisCh7.Braid.tB
  fin_cases i
  · simpa [RH.ThesisCh7.Braid.toSL2] using hA
  · have : etaChar RH.ThesisCh7.Braid.tB = zeta12 := by
      have h1 : zeta12 * etaChar RH.ThesisCh7.Braid.tB * (zeta12 - etaChar RH.ThesisCh7.Braid.tB) = 0 := by linear_combination hc
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (mul_ne_zero z0 b0)
      · exact (sub_eq_zero.1 h).symm
    simpa [RH.ThesisCh7.Braid.toSL2] using this

/-- **The full twist of the three strands**: it comes back to every place, `η²` gets the sign `−1` from it, and the light on a rung nothing. -/
theorem light_blind_to_twist {k : ℕ} (hn : n = 8 * k) (hE : EvenNormSq L) (hU : Unimodular L) (τ : UpperHalfPlane) :
    let z := RH.ThesisCh7.Braid.toSL2 ((PresentedGroup.of 0 * PresentedGroup.of 1) ^ 3)
    z = -1 ∧ etaChar z = -1 ∧ ((etaChar z) ^ (4 * k))⁻¹ = 1 ∧ lightZ L (z • τ : UpperHalfPlane) = lightZ L τ := by
  have e := RH.ThesisCh7.Braid.centre_image
  have h : etaChar (-1) = -1 := etaChar_values.2.2
  have h4 : ((etaChar (-1)) ^ (4 * k))⁻¹ = 1 := by rw [h, pow_mul, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_pow, inv_one]
  refine ⟨e, by rw [e, h], by rw [e, h4], ?_⟩
  rw [light_moves L hn hE hU, e, h4, one_mul]

/-! ## 3. Round a cycle of the billiard -/

/-- `η` is the exponential of the twenty-fourth part of the logarithm of `Δ`. -/
theorem eta_eq_exp {τ : ℂ} (hτ : 0 < τ.im) : Complex.exp (logD τ / 24) = ModularForm.eta τ := by
  rw [logD, show (2 * π * Complex.I * τ + 24 * ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n τ)) / 24 = 2 * π * Complex.I * τ / 24 + ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n τ) by ring, Complex.exp_add, Complex.cexp_tsum_eq_tprod (fun n => ModularForm.one_sub_eta_q_ne_zero n hτ) (log_summable hτ), ModularForm.eta, Function.Periodic.qParam]
  push_cast; rfl

/-- The matrix of a cycle as an element of the modular group. -/
def asSL {M : M2} (h : Pos M) : SL(2, ℤ) := ⟨M, by rw [Matrix.det_fin_two]; exact h.det⟩

theorem asSL_smul {M : M2} (h : Pos M) (τ : UpperHalfPlane) : ((asSL h • τ : UpperHalfPlane) : ℂ) = mobC M τ ∧ UpperHalfPlane.denom (asSL h) τ = jC M τ := by
  constructor
  · rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [asSL, mobC, jC]
  · rw [ModularGroup.denom_apply]; rfl

/-- **The winding is the character**: a matrix that turns the discriminant `w` times multiplies `η²` by the `w`-th power of `ζ₁₂`. -/
theorem winding_is_character {M : M2} {w : ℤ} (T : RH.EraKnot.Turns M w) : etaChar (asSL T.1) = zeta12 ^ w := by
  have τ := UpperHalfPlane.I
  have h1 := eta2_moves (asSL T.1) τ
  obtain ⟨m, d⟩ := asSL_smul T.1 τ
  have j0 : jC M τ ≠ 0 := jC_ne T.1 τ.2
  have sq : ∀ z : UpperHalfPlane, eta2 z = Complex.exp (logD z / 12) := fun z => by
    rw [eta2, ← eta_eq_exp z.2, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : eta2 (asSL T.1 • τ) = zeta12 ^ w * jC M τ * eta2 τ := by
    rw [sq, sq, m, T.2 τ τ.2, zeta12, ← Complex.exp_int_mul]
    nth_rewrite 2 [← Complex.exp_log j0]
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [h2, d] at h1
  exact (mul_right_cancel₀ j0 (mul_right_cancel₀ (eta2_ne_zero τ) h1)).symm

/-- **Once round a cycle**: if the discriminant winds `w` times round zero, the light on the rung `k` is turned by `k w` times two thirds of a turn. -/
theorem light_round {k : ℕ} (hn : n = 8 * k) (hE : EvenNormSq L) (hU : Unimodular L) {M : M2} {y l : ℝ} (A : Axis M y l) {w : ℤ} (T : RH.EraKnot.Turns M w) (s : ℝ) :
    lightZ L (w₁ M y l (s + Real.log l) / w₂ (s + Real.log l)) = (om ^ (2 * k)) ^ w * lightZ L (w₁ M y l s / w₂ s) := by
  set τ : UpperHalfPlane := UpperHalfPlane.mk (w₁ M y l s / w₂ s) (A.tau_im s) with hτ
  have w0 := w₂_ne s
  have e : w₁ M y l (s + Real.log l) / w₂ (s + Real.log l) = ((asSL T.1 • τ : UpperHalfPlane) : ℂ) := by
    obtain ⟨c1, c2⟩ := A.cycle_closed s
    have t1 : w₁ M y l s = (τ : ℂ) * w₂ s := by rw [hτ]; exact (div_mul_cancel₀ _ w0).symm
    rw [(asSL_smul T.1 τ).1, c1, c2, t1, mobC, jC, show (M 0 0 : ℂ) * (τ * w₂ s) + M 0 1 * w₂ s = ((M 0 0 : ℂ) * τ + M 0 1) * w₂ s by ring, show (M 1 0 : ℂ) * (τ * w₂ s) + M 1 1 * w₂ s = ((M 1 0 : ℂ) * τ + M 1 1) * w₂ s by ring, mul_div_mul_right _ _ w0]
  rw [e, light_moves L hn hE hU, winding_is_character T]
  have h : ((zeta12 ^ w) ^ (4 * k))⁻¹ = (om ^ (2 * k)) ^ w := by
    have a : (zeta12 ^ w) ^ (4 * k) = (om ^ k) ^ w := by rw [← zeta12_four, ← pow_mul, ← zpow_natCast, ← zpow_mul, mul_comm w, zpow_mul, zpow_natCast]
    have b : (om ^ k)⁻¹ = om ^ (2 * k) := inv_eq_of_mul_eq_one_right (by rw [← pow_add, show k + 2 * k = 3 * k by ring, pow_mul, om_cube, one_pow])
    rw [a, ← inv_zpow, b]
  rw [h]

/-- The phase closes exactly if three divides the rung times the winding. -/
theorem round_closes (k : ℕ) (w : ℤ) : (om ^ (2 * k)) ^ w = 1 ↔ (3 : ℤ) ∣ k * w := by
  have hp : IsPrimitiveRoot om 3 := by
    have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have e : Complex.exp (2 * π * Complex.I / (3 : ℕ)) = om := by rw [← RH.TurnHand.exp_third]; congr 1; push_cast; ring
    rwa [e] at h
  rw [← zpow_natCast, ← zpow_mul, hp.zpow_eq_one_iff_dvd]
  push_cast
  constructor
  · intro h; have : (3 : ℤ) ∣ 2 * (k * w) := by rwa [← mul_assoc]
    omega
  · intro h; rw [mul_assoc]; exact h.mul_left 2

/-- **Near the bang**: round a cycle of `2m` eras with `a₀, a₁, …` epochs the light on the rung `k` is turned by `k (a₀ − a₁ + …)` times two thirds of a turn. -/
theorem light_round_eras {k : ℕ} (hn : n = 8 * k) (hE : EvenNormSq L) (hU : Unimodular L) {x : ℝ} (hx : x ∈ PerT) {m : ℕ} (hm : 0 < m) (h : gaussMap^[2 * m] x = x) (s : ℝ) :
    let M := Pm x⁻¹ (2 * m)
    let l := dn M x⁻¹
    lightZ L (w₁ M x⁻¹ l (s + Real.log l) / w₂ (s + Real.log l)) = (om ^ (2 * k)) ^ (∑ i ∈ Finset.range m, (eraLen x (2 * i) - eraLen x (2 * i + 1))) * lightZ L (w₁ M x⁻¹ l s / w₂ s) := by
  simp only [eraLen_eq hx]
  exact light_round L hn hE hU (axis_of_cycle hx hm h) (turns_Pm (inv_pos.2 hx.1.1) m) s

/-! ## 4. The winding of a round -/

/-- **A round that winds `w` times gives a spinor the sign `(−1)^w`.** -/
theorem winding_sign (w : ℤ) : RH.PenroseSky.boost (Complex.I * (2 * π * w : ℝ)) = ((-1 : ℂ) ^ w) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have e : Complex.exp (Complex.I * (2 * π * w : ℝ) / 2) = (-1) ^ w := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]; congr 1; push_cast; ring
  have f : ((-1 : ℂ) ^ w)⁻¹ = (-1) ^ w := by rw [← inv_zpow]; norm_num
  rw [RH.PenroseSky.boost, Complex.exp_neg, e, f]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Light's round winds three times, once for each colour; that of `N` cells winds `N/143` times, a whole number exactly if `143 ∣ N`. -/
theorem round_winding (N : ℤ) : roundPhase N = 2 * π * (N / 143 : ℝ) ∧ roundPhase 429 = 2 * π * (3 : ℤ) ∧ ((∃ w : ℤ, roundPhase N = 2 * π * w) ↔ (143 : ℤ) ∣ N) := by
  have hp := pi_pos
  refine ⟨by rw [roundPhase]; ring, by rw [roundPhase]; push_cast; ring, ?_⟩
  constructor
  · rintro ⟨w, h⟩
    have h1 : (N : ℝ) = 143 * w := by rw [roundPhase] at h; field_simp at h; linarith
    exact ⟨w, by exact_mod_cast h1⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, by rw [roundPhase]; push_cast; ring⟩

/-- **One cell short and one cell over**: the two have opposite masses, and their cells together are two closed rounds of light. -/
theorem pair_closes (m : ℝ) (N : ℤ) : twistMass m (858 - N) = -twistMass m N ∧ twistMass m 430 = -twistMass m 428 ∧ twistMass m (428 + 430) = 0 := by
  have h : ∀ N : ℤ, twistMass m (858 - N) = -twistMass m N := fun N => by
    rw [twist_mass, twist_mass, show π * ((858 - N : ℤ) : ℝ) / 429 = 2 * π - π * N / 429 by push_cast; ring, sin_two_pi_sub]; ring
  refine ⟨h N, by simpa using h 428, ?_⟩
  rw [twist_mass, show π * ((428 + 430 : ℤ) : ℝ) / 429 = 2 * π by push_cast; ring, sin_two_pi]; ring

end RH.LightVortex

end

#print axioms RH.LightVortex.eta2_moves
#print axioms RH.LightVortex.light_moves
#print axioms RH.LightVortex.crossing_phase
#print axioms RH.LightVortex.light_blind_to_twist
#print axioms RH.LightVortex.eta_eq_exp
#print axioms RH.LightVortex.winding_is_character
#print axioms RH.LightVortex.light_round
#print axioms RH.LightVortex.round_closes
#print axioms RH.LightVortex.light_round_eras
#print axioms RH.LightVortex.winding_sign
#print axioms RH.LightVortex.round_winding
#print axioms RH.LightVortex.pair_closes
