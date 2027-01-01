import Vendor.Whole.Jan01.LightVortex.Mobius
import Vendor.Whole.Dec24.PenroseProcess.PenroseProcess

/-!
# Energy becomes matter by becoming spin, and Frobenius does it

Tom, 2027-01-01: "energy converts to matter by changing it to spin", "via frobenius".

**What the tree had**, used by name: light beside and round a loop (`light_is_matter`, `closes_iff`, `Mobius.lean`); Frobenius as a spinor of space-time (`curve_moves`) and its mass (`frobenius_mass`); Christodoulou's formula for a hole (`RH.PenroseProcess.christodoulou`).

**1. On the loop.** `ω² = p² + k²`: what runs along, and what goes round.
* **`rest_is_all_spin`**: light of the energy `ω` is at rest, `p = 0`, exactly if all of it goes round, `|k| = ω`; and what goes round is its angular momentum over the radius.
* **`never_alone`**: the sum of `n` waves of the Möbius loop closes as light exactly if `n` is even. So light makes such matter in pairs only. **`light_makes_two`**: the least light with angular momentum one is two least waves, and its energy is the sum of theirs.

**2. By Frobenius.** For an elliptic curve over `𝔽_p` with the trace `a` and an eigenvalue `α`:
* **`frobenius_shares`**: `p = (a/2)² + (Im α)²`: the equation of the loop, with the energy `√p`, the part `a/2` that runs and the part `Im α` that turns. The second is never zero, and it is what `frobenius_mass` has as the mass: `M² = 3 (Im α)² ≤ 3p`.
* **`all_turned_iff`**: the running part is zero exactly if `α² = −p`. This is the curve with the trace 0, for `p ≥ 5` the supersingular one.
* **`frobenius_is_half_round`**: then two steps of Frobenius turn space-time once and give the spinor the sign `−1`, and one step is, up to its scale `√p`, what going half way round does to the wave of the Möbius loop.

**3. In gravity.** **`hole_is_the_same`**: the mass of a Kerr hole obeys `M² = m² + (J/R)²`, with `m` its mass without spin and `R` the radius of its horizon as an area, `4πR²`. It is the equation of the loop, with the spin over the radius in the same place.

**What it teaches.** In the three the energy that turns enters in the same way, squared and beside the rest, as spin over a radius. A curve of trace 0 is light at rest. The places of the electron's network at 197 are the supersingular curves, and those of them that are defined over `𝔽₁₉₇` have the trace 0.

**What does not come out.** A process: nothing here makes running light turn round, in time. It says what the two states are and what they can come from. In a hole at most half of `M²` is spin (`RH.PenroseProcess.half_le_irrShare`), on the loop all of it; and the electron, as a hole, would be past the greatest spin, where part 3 does not hold. That `√p` is an energy is a reading.

**Triviality check.** `frobenius_shares` is `|α|² = p`. `hole_is_the_same` is Christodoulou's formula with `R = 2 M_irr`. The content is that the sign of the Möbius loop is that of the square of Frobenius.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Real

/-! ## 1. On the loop -/

/-- **Light is at rest exactly if all its energy goes round.** -/
theorem rest_is_all_spin {ω p k R : ℝ} (hω : 0 ≤ ω) (hR : 0 < R) (h : ω ^ 2 = p ^ 2 + |k| ^ 2) : (p = 0 ↔ |k| = ω) ∧ |k| = |k * R| / R := by
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, ?_⟩
  · rw [e] at h
    exact (pow_left_inj₀ (abs_nonneg k) hω (two_ne_zero)).1 (by linarith)
  · rw [e] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  · rw [abs_mul, abs_of_pos hR, mul_div_cancel_right₀ _ hR.ne']

/-- **Matter of this kind is never alone**: `n` waves of the Möbius loop together close as light exactly if `n` is even. -/
theorem never_alone {R : ℝ} {n : ℕ} (k : Fin n → ℝ) (h : ∀ i, Closes R (1 / 2) (k i)) : Closes R 0 (∑ i, k i) ↔ Even n := by
  choose j hj using fun i => closes_iff.1 (h i)
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ∑ i, j i := ⟨_, rfl⟩
  have e : (∑ i, k i) * R = S + (n : ℝ) / 2 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => hj i, Finset.sum_add_distrib, hS]; push_cast; simp; ring
  rw [closes_iff, e]
  constructor
  · rintro ⟨i, hi⟩
    have h1 : (n : ℝ) = ((2 * (i - S) : ℤ) : ℝ) := by push_cast; linarith
    have h2 : (n : ℤ) = 2 * (i - S) := by exact_mod_cast h1
    exact (Int.even_coe_nat n).1 ⟨i - S, by omega⟩
  · rintro ⟨r, hr⟩
    have hr' : (n : ℝ) = r + r := by exact_mod_cast hr
    exact ⟨S + r, by rw [hr']; push_cast; ring⟩

/-- **The least light with angular momentum one is two least waves of matter**, and has the energy of both. -/
theorem light_makes_two {R : ℝ} (hR : 0 < R) : Closes R 0 (1 / R) ∧ 1 / R * R = 1 ∧ 1 / R = 1 / (2 * R) + 1 / (2 * R) := by
  refine ⟨closes_iff.2 ⟨1, by field_simp; norm_num⟩, by field_simp, by field_simp; norm_num⟩

/-! ## 2. By Frobenius -/

/-- **Frobenius shares `p` between what runs and what turns**: half the trace, and the imaginary part of its eigenvalue, which is never zero. -/
theorem frobenius_shares {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (hk : Nat.card k = p) (W : WeierstrassCurve k) [W.IsElliptic] :
    ∃ α : ℂ, α + (starRingEnd ℂ) α = W.traceOfFrobenius ∧ α * (starRingEnd ℂ) α = p ∧ α.re = (W.traceOfFrobenius : ℝ) / 2 ∧ (p : ℝ) = ((W.traceOfFrobenius : ℝ) / 2) ^ 2 + α.im ^ 2 ∧ 0 < α.im ^ 2 ∧ 3 * α.im ^ 2 ≤ 3 * p := by
  obtain ⟨α, h1, h2, h3, -⟩ := frobenius_mass hk W
  have r1 : α.re = (W.traceOfFrobenius : ℝ) / 2 := by
    have := congrArg Complex.re h1
    simp at this; linarith
  have r2 : α.re ^ 2 + α.im ^ 2 = (p : ℝ) := by
    have := congrArg Complex.re h2
    simp at this; linarith
  rw [r1] at r2
  exact ⟨α, h1, h2, r1, by linarith, by nlinarith, by nlinarith [sq_nonneg ((W.traceOfFrobenius : ℝ) / 2)]⟩

/-- **All of it turns exactly if the square of Frobenius is `−p`.** -/
theorem all_turned_iff {p : ℝ} (hp : 0 < p) {α : ℂ} (h : α * (starRingEnd ℂ) α = p) : α.re = 0 ↔ α ^ 2 = -(p : ℂ) := by
  have r2 : α.re ^ 2 + α.im ^ 2 = p := by
    have := congrArg Complex.re h
    simp at this; linarith
  constructor
  · intro e
    rw [e] at r2
    apply Complex.ext
    · simp [pow_two, e]; nlinarith
    · simp [pow_two, e]
  · intro e
    have i := congrArg Complex.im e
    have r := congrArg Complex.re e
    simp [pow_two] at i r
    have : α.re * α.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · rw [h0] at r; nlinarith

/-- **With nothing that runs, two steps of Frobenius are one turn of space-time and the sign `−1` of the spinor**; and one step, without its scale, is what going half way round does to the least wave of the Möbius loop. -/
theorem frobenius_is_half_round {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 < R) :
    let α : ℂ := (√(p : ℝ) : ℝ) * Complex.exp ((π / 2 : ℝ) * Complex.I)
    α ^ 2 = -(p : ℂ) ∧ RH.PenroseSky.boost (Complex.I * (2 * (π / 2) : ℝ)) * RH.PenroseSky.boost (Complex.I * (2 * (π / 2) : ℝ)) = -1 ∧
      ∀ s, loopWave (1 / (2 * R)) (s + π * R) = α / (√(p : ℝ) : ℝ) * loopWave (1 / (2 * R)) s := by
  intro α
  have hI : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by push_cast; exact Complex.exp_pi_div_two_mul_I
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 h0).ne'
  have hα : α = (√(p : ℝ) : ℝ) * Complex.I := by simp only [α, hI]
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [hα, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, sq_sqrt h0.le]; push_cast; ring
  · have h := winding_sign 1
    rw [boost_mul, ← mul_add, ← Complex.ofReal_add, show 2 * (π / 2) + 2 * (π / 2) = 2 * π * ((1 : ℤ) : ℝ) by push_cast; ring, h]
    simp
  · rw [hα, mul_div_cancel_left₀ _ hs, ← hI, loopWave, loopWave, ← Complex.exp_add]
    congr 1
    rw [← add_mul, ← Complex.ofReal_add]; congr 2; field_simp; ring

/-! ## 3. In gravity -/

open RH.PenroseProcess RH.FabricEntropy in
/-- **A turning hole obeys the same equation**: its mass squared is the square of its mass without spin and that of its spin over the radius `R` of its horizon, `4πR²` the area. -/
theorem hole_is_the_same {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hM : 0 < M) :
    ∃ m R : ℝ, 0 < m ∧ 0 < R ∧ 4 * π * R ^ 2 = area M a ∧ M ^ 2 = m ^ 2 + (angMom M a / R) ^ 2 := by
  have hp : 0 < irrSq M a := by
    have := half_le_irrShare ha h hM
    rw [irrShare, le_div_iff₀ (by positivity)] at this
    nlinarith [pow_pos hM 2]
  refine ⟨√(irrSq M a), 2 * √(irrSq M a), sqrt_pos.2 hp, by have := sqrt_pos.2 hp; positivity, ?_, ?_⟩
  · rw [mul_pow, sq_sqrt hp.le, irrSq]; have := pi_pos; field_simp; ring
  · rw [div_pow, mul_pow, sq_sqrt hp.le, christodoulou ha h hM]; norm_num

end RH.LightVortex

end

#print axioms RH.LightVortex.rest_is_all_spin
#print axioms RH.LightVortex.never_alone
#print axioms RH.LightVortex.light_makes_two
#print axioms RH.LightVortex.frobenius_shares
#print axioms RH.LightVortex.all_turned_iff
#print axioms RH.LightVortex.frobenius_is_half_round
#print axioms RH.LightVortex.hole_is_the_same
