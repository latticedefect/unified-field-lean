import Vendor.Whole.Dec30.ShannonGravity.CuspFlip

/-!
# One flip

Tom, 2026-12-30: "One statement"; "This is the bedrock"; "it is energy"; "whay its h/2".

There is one flip, `z ↦ −1/z`. **`one_flip`** says in one statement, with no hypothesis, what it is and what it holds. `held M a = (2 arcosh (max (M/a) (a/M)))²`, a function of the mass and the spin of a hole and nothing else.

1. **What it is.** `phase`: as a phase it is `h/2`, the least action that changes a sign. `rate`: as a rate it is energy, `h/2` times the temperature. `cells`: on cells, each flipped or not, it is the tensor power of one hole.
2. **The vacuum.** `vacuum`: the vacuum's energy with a scalar's radiation is `√κ/240` times the sixteen words of `E₈`'s code. `balance`: the flip takes the words to themselves, and so the vacuum's energy to Stefan and Boltzmann's law.
3. **Light.** `light`: light's energy is made of the weights of the gluon's two words, `0000` and `1111`.
4. **The law.** `swap`: the flip exchanges the two horizons of every hole. `law`: in a ring of `N` springs, at a horizon point of any hole, it holds `held M a / N` at the least. `rest`: that is nothing exactly where mass and spin are equal.
5. **The cases of the law.** `axes`: Frobenius at a prime `p` in an even dimension `D = 2c + 2` is `c + 1` holes; the one at the axis `j` has `held = (2j log p)²`; as many are open as a hole in `D` dimensions has planes of rotation. `photon`: the photon at `q` has `held = (log q)²`; at
   `q = p³` and `q = p` these are light's two pieces. `matter`: `Δ` at every prime with `τ(p) ≠ 0`, and every elliptic curve over `𝔽_p` with `a_p ≠ 0`, have `held > 0`. `zeros`: at every prime the boost of a zero of `ζ` has `held = 0`, the Riemann hypothesis; and its turn
   has `held > 0` at every prime but at most one.

**What it teaches.** Energy is how far a thing is from its own flip. The vacuum and its radiation, the two hands of the gluon, the two horizons of a hole, the two numbers of Frobenius and the two sides of the critical line are exchanged by one map, and what is at rest is what that map leaves in place.

**Correction to `MatterFlip.lean`**: that `Δ` never rests needs no bound of Deligne's, only that `4p¹¹` is not a square (`matter_held`). Deligne's bound says on which wall it is: that it turns and is not boosted.

**Triviality check.** The statement gathers theorems of this folder; new here is that the axes, the photon, `Δ`, the curves and the zeros are values of one function `held`, and the correction above. `rest` with `rh` is `Re s = ½` in other words.

How it goes from cell to cell is `Travel.lean`, where `RH.Travel.one_flip_moves` adds it to this statement.

What is not here: that space is such a ring; the temperature of the real sky or the measured energy of the vacuum; cusp forms in general, which need the named bounds (`CuspFlip.lean`).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.OneFlip

open UpperHalfPlane RH.FrobeniusAxes RH.FlipWords RH.LightWords RH.MatterFlip RH.ZeroFlip
open RH.HoleComplexTime (HorizonPt horizon_flip)
open RH.BilliardBound (W)
open RH.RingFlux (flux energies)
open RH.ThroatLattice (cellE cellO codeSum)
open RH.CodeLadder (hamGen)
open RH.RadiationEntropy (gasEnergy)
open RH.FlipTemperature (temp)
open RH.HeatRamanujan (pairSum)
open RH.LightCone (lam)
open RH.Rank16Holonomy (tau)
open RH.GluedGenus (rotationPlanes IsFrobeniusAt diagCyc)
open RH.ShtukaFamily (photonExps)

/-- **What the flip holds at a hole** of mass `M` and spin `a`, times the number of springs. -/
def held (M a : ℝ) : ℝ := (2 * Real.arcosh (odds M a)) ^ 2

/-! ## 1. The cases of the law -/

variable {M a : ℝ}

theorem held_eq_zero_iff (hM : 0 < M) (ha : 0 < a) : held M a = 0 ↔ M = a := by
  have h := flip_rests_iff (n := 0) hM ha
  simpa [held] using h

theorem held_pos_iff (hM : 0 < M) (ha : 0 < a) : 0 < held M a ↔ M ≠ a := by
  rw [Ne, ← held_eq_zero_iff hM ha]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)⟩

/-- A hole boosted by `x`: `M = a cosh x` holds `(2x)²`. -/
theorem held_boost (ha : 0 < a) (x : ℝ) : held (a * Real.cosh x) a = (2 * x) ^ 2 := by
  have hc := Real.cosh_pos x
  have ho : odds (a * Real.cosh x) a = Real.cosh x := by
    have e1 : a * Real.cosh x / a = Real.cosh x := by field_simp
    have e2 : a / (a * Real.cosh x) = (Real.cosh x)⁻¹ := by field_simp
    rw [odds, e1, e2]
    exact max_eq_left ((inv_le_one_of_one_le₀ (Real.one_le_cosh x)).trans (Real.one_le_cosh x))
  rw [held, ho, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg x), mul_pow, sq_abs, ← mul_pow]

/-- The real part `β` of a pair at `q`. -/
theorem held_depth {q : ℝ} (hq : 0 < q) (β : ℝ) : held (pairSum q β / 4) (√q / 2) = ((2 * β - 1) * Real.log q) ^ 2 := by
  have hs := Real.sqrt_pos.2 hq
  rw [pairSum_cosh hq, show 2 * √q * Real.cosh ((β - 1 / 2) * Real.log q) / 4 = √q / 2 * Real.cosh ((β - 1 / 2) * Real.log q) by ring, held_boost (by positivity)]
  congr 1; ring

/-- The photon at `q`. -/
theorem held_photon {q : ℝ} (hq : 0 < q) : held ((q + 1) / 4) (√q / 2) = Real.log q ^ 2 := by
  have h := held_depth hq 0
  rw [pairSum, Real.rpow_zero, sub_zero, Real.rpow_one, add_comm] at h
  rw [h]; ring

/-- The axis `j` of Frobenius at `p`. -/
theorem held_axis {p c j : ℕ} (hp : 1 < p) (hj : j ≤ c) : held (holeM p c j) (holeA p c) = (2 * j * Real.log p) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have e1 : (p : ℝ) ^ j = Real.exp (j * Real.log p) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  have e : holeM p c j = holeA p c * Real.cosh (j * Real.log p) := by
    have h1 : (p : ℝ) ^ c = (p : ℝ) ^ (c - j) * (p : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
    rw [holeM_eq, holeA_eq, Real.cosh_eq, Real.exp_neg, ← e1, pow_add, h1]
    field_simp; ring
  rw [e, held_boost (holeA_pos hp c)]
  congr 1; ring

/-- **`Δ` never rests**, with no bound of Deligne's: `4p¹¹` is not a square. -/
theorem matter_held {p : ℕ} (hp : p.Prime) (h0 : tau p ≠ 0) : 0 < held (matterM p) (matterA p) := by
  rw [held_pos_iff (matterM_pos h0) (matterA_pos hp)]
  intro h
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ 11 := by positivity
  have h1 : |(tau p : ℝ)| = 2 * √((p : ℝ) ^ 11) := by unfold matterM matterA at h; linarith
  have h2 : (tau p : ℝ) ^ 2 = 4 * (p : ℝ) ^ 11 := by rw [← sq_abs, h1, mul_pow, Real.sq_sqrt hq]; norm_num
  exact RH.LadderHoles.sq_ne_four_pow_eleven hp (tau p) (by exact_mod_cast h2)

/-- An elliptic curve over `𝔽_p` never rests where `a_p ≠ 0`. -/
theorem curve_held {p : ℕ} [hp : Fact p.Prime] (E : WeierstrassCurve (ZMod p)) (h0 : E.traceOfFrobenius ≠ 0) : 0 < held (|(E.traceOfFrobenius : ℝ)| / 4) (√(p : ℝ) / 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hs := Real.sqrt_pos.2 hp0
  have h0' : (E.traceOfFrobenius : ℝ) ≠ 0 := by exact_mod_cast h0
  rw [held_pos_iff (by positivity) (by positivity)]
  intro h
  have h1 : |(E.traceOfFrobenius : ℝ)| = 2 * √(p : ℝ) := by linarith
  have h2 : (E.traceOfFrobenius : ℝ) ^ 2 = 4 * (p : ℝ) := by rw [← sq_abs, h1, mul_pow, Real.sq_sqrt hp0.le]; norm_num
  exact RH.CuspFlip.four_mul_ne_sq (p := p) E.traceOfFrobenius (by exact_mod_cast h2)

section zero
variable {s : ℂ}

/-- The boost of a zero holds nothing. -/
theorem zero_boost_held (h1 : riemannZeta s = 0) (h2 : ¬∃ m : ℕ, s = -2 * (m + 1)) (h3 : s ≠ 1) {p : ℕ} (hp : p.Prime) : held (pairSum p s.re / 4) (√(p : ℝ) / 2) = 0 := by
  rw [held_depth (by exact_mod_cast hp.pos), RH.riemann_hypothesis s h1 h2 h3]; norm_num

/-- Its turn holds more than nothing at every prime but at most one. -/
theorem zero_turn_held (h1 : riemannZeta s = 0) (h2 : ¬∃ m : ℕ, s = -2 * (m + 1)) (h3 : s ≠ 1) :
    {p : ℕ | p.Prime ∧ ¬((lam p s).re ≠ 0 ∧ 0 < held (|(lam p s).re| / 4) (√(p : ℝ) / 2))}.Subsingleton := by
  refine (one_prime_at_most h1 h2 h3).anti ?_
  rintro p ⟨hp, h⟩
  refine ⟨hp, ?_⟩
  by_contra hk
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs := Real.sqrt_pos.2 hp0
  obtain ⟨hz, hpos, -⟩ := zero_keeps_turning h1 h2 h3 hp hk
  have h0 := (value_place_iff hp0).2 hz
  refine h ⟨h0, ?_⟩
  rw [held_pos_iff (by positivity) (by positivity)]
  intro he
  have h4 : |(lam p s).re| = 2 * √(p : ℝ) := by linarith
  rw [zero_value h1 h2 h3 hp, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * √(p : ℝ))] at h4
  have h5 : |Real.cos (s.im * Real.log p)| = 1 := by
    have h6 : 2 * √(p : ℝ) * (|Real.cos (s.im * Real.log p)| - 1) = 0 := by linarith
    have h7 := (mul_eq_zero.1 h6).resolve_left (by positivity)
    linarith
  rw [h5, div_one] at hpos
  simp at hpos

end zero

/-! ## 2. The statement -/

/-- **One flip.** What `z ↦ −1/z` is, what it exchanges, and what it holds. -/
structure Statement : Prop where
  /-- As a phase it is `h/2`: the least action that changes a sign. -/
  phase : IsLeast {S : ℝ | 0 < S ∧ Complex.exp (S * Complex.I) = -1} (planckH / 2)
  /-- As a rate it is energy: at a horizon of surface gravity `k`, `h/2` times the temperature. -/
  rate : ∀ k : ℝ, k ≠ 0 → k / 2 = planckH / 2 * temp k
  /-- On `n` cells it is the `n`-th tensor power of one hole. -/
  cells : ∀ (n : ℕ) (s : ℝ), 0 < s → words n (1 / s) = √(s / 2) ^ n • RH.OpenAIERH.Tensor.walsh ℝ (words n s)
  /-- The vacuum's energy with a scalar's radiation is the sixteen words of `E₈`'s code. -/
  vacuum : ∀ κ T : ℝ, 0 < κ → 0 < T → gasEnergy 1 0 0 κ T + √κ / 240 = √κ / 240 * codeSum hamGen (cellE (√κ / (planckH * T))) (cellO (√κ / (planckH * T)))
  /-- The flip takes the words to themselves, and the vacuum's energy to Stefan and Boltzmann's law. -/
  balance : (∀ y : ℝ, 0 < y → codeSum hamGen (cellE (1 / y)) (cellO (1 / y)) = y ^ 4 * codeSum hamGen (cellE y) (cellO y)) ∧
    ∀ κ T : ℝ, 0 < κ → 0 < T → √κ / 240 / (√κ / (planckH * T)) ^ 4 = Real.pi ^ 2 / 30 * (2 * Real.pi ^ 2 / (κ * √κ)) * T ^ 4
  /-- Light's energy, with its vacuum's, is made of the weights of the gluon's two words. -/
  light : ∀ κ T : ℝ, 0 < κ → 0 < T → gasEnergy 2 2 0 κ T + 11 / 120 * √κ =
    √κ / 120 * ((gluonUp (√κ / (planckH * T)) + gluonDown (√κ / (planckH * T))) ^ 2 + 12 * (gluonUp (√κ / (planckH * T)) * gluonDown (√κ / (planckH * T)))) -
      √κ / (24 * Real.pi) * deriv (fun t => Real.log (gluonUp t * gluonDown t * (gluonUp t - gluonDown t) ^ 4)) (√κ / (planckH * T))
  /-- It exchanges the two horizons of every hole. -/
  swap : ∀ (M a : ℝ) (z : ℍ), HorizonPt M a z → HorizonPt M a (ModularGroup.S • z : ℍ)
  /-- **The law**: every hole has a horizon point, there are links with the flip, and there the flip holds `held M a / N` at the least. -/
  law : ∀ M a : ℝ, 0 < M → 0 < a → (∃ z : ℍ, HorizonPt M a z) ∧ ∀ n : ℕ, (∃ ℓ : Fin (n + 1) → W, ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) ∧
    ∀ ℓ : Fin (n + 1) → W, (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt M a z → IsLeast (energies ℓ z) (held M a / (n + 1))
  /-- It rests exactly where mass and spin are equal. -/
  rest : ∀ M a : ℝ, 0 < M → 0 < a → (held M a = 0 ↔ M = a)
  /-- Frobenius at `p` in the dimension `2c + 2`: `c + 1` holes, the axis `j` holds `(2j log p)²`, and the open ones are as many as the planes of rotation. -/
  axes : ∀ p : ℕ, p.Prime → ∀ c : ℕ,
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Field.absoluteGaloisGroup ℚ), p ≠ ℓ → IsFrobeniusAt σ p →
      (diagCyc ℓ (photonExps (2 * c + 2)) σ : Matrix (Fin (2 * c + 2)) (Fin (2 * c + 2)) (PadicAlgCl ℓ)).charpoly =
        ∏ j ∈ Finset.range (c + 1), (Polynomial.X ^ 2 - Polynomial.C ((axisSum p c j : ℕ) : PadicAlgCl ℓ) * Polynomial.X + Polynomial.C ((p : PadicAlgCl ℓ) ^ (2 * c)))) ∧
    (∀ j ≤ c, holeM p c j = (axisSum p c j : ℝ) / 4 ∧ held (holeM p c j) (holeA p c) = (2 * j * Real.log p) ^ 2) ∧
    {j ∈ Finset.range (c + 1) | 0 < RH.KerrComplexTime.D (holeM p c j) (holeA p c)}.card = rotationPlanes (2 * c + 2)
  /-- The photon at `q`; at `p³` and at `p` these are the two pieces of light. -/
  photon : ∀ q : ℝ, 0 < q → held ((q + 1) / 4) (√q / 2) = Real.log q ^ 2
  /-- Matter never rests: `Δ`, and every elliptic curve. -/
  matter : (∀ p : ℕ, p.Prime → tau p ≠ 0 → 0 < held (matterM p) (matterA p)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p)), E.traceOfFrobenius ≠ 0 → 0 < held (|(E.traceOfFrobenius : ℝ)| / 4) (√(p : ℝ) / 2)
  /-- The zeros of `ζ`: the boost is at rest at every prime, the turn at no two. -/
  zeros : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ m : ℕ, s = -2 * (m + 1)) → s ≠ 1 →
    (∀ p : ℕ, p.Prime → held (pairSum p s.re / 4) (√(p : ℝ) / 2) = 0) ∧
      {p : ℕ | p.Prime ∧ ¬((lam p s).re ≠ 0 ∧ 0 < held (|(lam p s).re| / 4) (√(p : ℝ) / 2))}.Subsingleton

theorem shape_pos {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) : 0 < √κ / (planckH * T) := by
  have := Real.sqrt_pos.2 hκ
  have := Real.pi_pos
  unfold planckH; positivity

/-- **One flip, one law, no hypothesis.** -/
theorem one_flip : Statement where
  phase := flip_is_half_h
  rate k hk := (energy_is_flips hk).2.2.2
  cells n _ hs := flip_is_tensor n hs
  vacuum _ _ hκ hT := energy_is_words hκ hT
  balance := ⟨fun _ hy => flip_keeps_words hy, fun _ _ hκ hT => (vacuum_and_radiation hκ hT (shape_pos hκ hT)).2.2.2⟩
  light _ _ hκ hT := light_from_gluons hκ hT (shape_pos hκ hT)
  swap M a z h := by
    have e : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by rw [modular_S_smul]; show (-(z : ℂ))⁻¹ = _; rw [← neg_inv, neg_div, one_div]
    rw [e]; exact (horizon_flip h).2.1
  law _ _ hM ha := ⟨exists_place hM ha, fun n => ⟨exists_flip n, fun _ hℓ _ h => flip_energy hM ha hℓ h⟩⟩
  rest _ _ hM ha := held_eq_zero_iff hM ha
  axes _ hp c := ⟨fun ℓ _ _ hpl hσ => frob_charpoly c ℓ hp hpl hσ, fun _ hj => ⟨rfl, held_axis hp.one_lt hj⟩, open_count hp.one_lt c⟩
  photon _ hq := held_photon hq
  matter := ⟨fun _ hp h0 => matter_held hp h0, fun _ _ E h0 => curve_held E h0⟩
  zeros _ h1 h2 h3 := ⟨fun _ hp => zero_boost_held h1 h2 h3 hp, zero_turn_held h1 h2 h3⟩

end RH.OneFlip

end
