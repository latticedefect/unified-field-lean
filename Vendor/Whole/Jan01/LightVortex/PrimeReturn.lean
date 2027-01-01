import Vendor.Whole.Jan01.LightVortex.ReturnTorus
import Vendor.Whole.Jan01.LightVortex.ReturnFactor
import Vendor.Whole.Jan01.DeltaUniverse.Flat
import Vendor.Whole.Dec31.ThesisCh6.Characters
import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Vendor.Whole.Dec25.PenroseFigures.ImpossibleStaircase

/-!
# Every prime is a return: a torus or a circle, and Lehmer's conjecture is that `Δ` never closes

Tom, 2027-01-01: "do you want to see what wires on our side of it". The collapse of a fluid comes home smaller by `e^{−P}` and turned by an angle, and what it is on all scales is a torus if the turn never closes and a circle if it does (`ReturnTorus.lean`). On our side the same data stand at every prime: the scale `log p`, the length of the closed orbit of `p` (`RH.MeetIntegers`), and the turn `2θ_p`, `θ_p` the angle of Frobenius, `2 cos θ_p = a_p/√p`. Which of the two it is was decided in chapter 6: `RH.ThesisCh6.Characters.rational_satake` and `satake_prime`.

* **`angle_closes`**: if `θ/π` is rational and `(2 cos θ)² = b²/p`, then `b = 0`, or `p = 2` and `b² = 4`, or `p = 3` and `b² = 9`.
* **`prime_torus`**: so at a prime from `5` on, with `b ≠ 0`, the return of `p` is a two-dimensional torus. **`prime_circle`**: with `b = 0` it is a circle of length `2 log p`: two returns, `log p²`, close.
* **`curve_return`**: for an elliptic curve over `𝔽_p`, `p ≥ 5`: a torus if the curve is ordinary (trace not zero), a circle if it is supersingular. No hypothesis.
* **`lehmer_iff_never_closes`**: for Ramanujan's `Δ`, with Deligne's bound, Lehmer's conjecture `τ(p) ≠ 0` is that the turn of no prime closes. `delta_torus_below`: it is a torus at every prime below `396156469247999`.
* **`frobenius_factor`**: the factor of the turn is `(1 − X)(1 − (b²/p − 2)X + X²)`, the symmetric square's at `p`, from the count of points alone.
* **`prime_hole`**: for every prime there is a Kerr hole whose light, after each turn, is itself and `p` times larger: the return of the prime without its turn is that of a hole.

**What it teaches.** The return is one object, a scale and a turn, and it stands in light, in a hole, in a collapse and at every prime. The integers have one for each prime, and so a whole Euler product. Ordinary or supersingular is torus or circle. All the primes of a finite set on one clock, in one vacuum spacetime: `OneClock.lean`.

**Triviality check.** The path is the model path of `ReturnTorus` (`turning`), made from the two numbers `log p` and `2θ_p`; the content is which angles close. That the returns of different primes are independent is in the tree for `Δ` (`RH.PhaseIndependence.deltaAngles_linearIndependent_of`).

**Not here.** That a torus is not a circle is not used and not proved: `lehmer_iff_never_closes` is about the angle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set

/-- Not irrational over `π` is a rational multiple of `π`. -/
theorem rational_turn {θ : ℝ} (h : ¬Irrational (θ / Real.pi)) : ∃ r : ℚ, θ = r * Real.pi := by
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational h
  exact ⟨r, by rw [← hr, div_mul_cancel₀ _ Real.pi_ne_zero]⟩

/-- **Which turns of a prime close.** -/
theorem angle_closes {p : ℕ} (hp : p.Prime) {b : ℤ} {θ : ℝ} (h : (2 * Real.cos θ) ^ 2 = (b : ℝ) ^ 2 / p) (hr : ¬Irrational (θ / Real.pi)) :
    b = 0 ∨ (p = 2 ∧ b ^ 2 = 4) ∨ (p = 3 ∧ b ^ 2 = 9) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc := RH.ThesisCh6.Characters.rational_satake (q := (b : ℚ) ^ 2 / p) (rational_turn hr) (by rw [h]; push_cast; ring)
  obtain ⟨s1, s4, s2, s3⟩ := RH.ThesisCh6.Characters.satake_prime (a := b.natAbs) hp
  have nat : ∀ c : ℕ, (b : ℚ) ^ 2 / p = c → b.natAbs ^ 2 = c * p := fun c hc => by
    rw [div_eq_iff hp0] at hc
    have h1 : b ^ 2 = (c * p : ℤ) := by exact_mod_cast hc
    have h2 : ((b.natAbs ^ 2 : ℕ) : ℤ) = ((c * p : ℕ) : ℤ) := by push_cast; rw [sq_abs, h1]
    exact_mod_cast h2
  have sq : ∀ n : ℕ, b.natAbs = n → b ^ 2 = (n : ℤ) ^ 2 := fun n hn => by rw [← hn, Int.natCast_natAbs, sq_abs]
  rcases hc with h0 | h1 | h2 | h3 | h4
  · left
    have := nat 0 (by simpa using h0)
    rw [zero_mul] at this
    exact Int.natAbs_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · exact absurd (by simpa using nat 1 (by simpa using h1)) s1
  · obtain ⟨e1, e2⟩ := s2 (nat 2 (by simpa using h2))
    exact Or.inr (Or.inl ⟨e1, by rw [sq _ e2]; norm_num⟩)
  · obtain ⟨e1, e2⟩ := s3 (nat 3 (by simpa using h3))
    exact Or.inr (Or.inr ⟨e1, by rw [sq _ e2]; norm_num⟩)
  · exact absurd (nat 4 (by simpa using h4)) s4

/-- **At a prime from 5 on whose trace is not zero the return is a torus.** -/
theorem prime_torus {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {b : ℤ} (hb : b ≠ 0) {θ : ℝ} (h : (2 * Real.cos θ) ^ 2 = (b : ℝ) ^ 2 / p) :
    Irrational (θ / Real.pi) ∧ Nonempty (Turns × AddCircle (Real.log p) ≃ₜ Limits (turning (2 * θ) (Real.log p))) := by
  have hi : Irrational (θ / Real.pi) := by
    by_contra hn
    rcases angle_closes hp h hn with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hb h1
    · omega
    · omega
  refine ⟨hi, torus_occurs (Real.log_pos (by exact_mod_cast hp.one_lt)) ?_⟩
  rwa [mul_div_mul_left _ _ two_ne_zero]

/-- The half-turn has order two. -/
theorem half_turn_order : addOrderOf ((Real.pi : ℝ) : Turns) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_eq_prime ?_ fun h => ?_
  · rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]; exact AddCircle.coe_period _
  · obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).1 h
    rw [zsmul_eq_mul] at hn
    have h1 : (n : ℝ) * 2 = 1 := by
      have := Real.pi_ne_zero
      field_simp at hn
      linarith
    have h2 : n * 2 = 1 := by exact_mod_cast h1
    omega

/-- **At a prime whose trace is zero the return is a circle**, closed after two returns: its length is `2 log p`. -/
theorem prime_circle {p : ℕ} (hp : p.Prime) {θ : ℝ} (h : Real.cos θ = 0) : Nonempty (AddCircle (2 * Real.log p) ≃ₜ Limits (turning (2 * θ) (Real.log p))) := by
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
  have e : ((2 * θ : ℝ) : Turns) = ((Real.pi : ℝ) : Turns) := by
    rw [show 2 * θ = Real.pi + k • (2 * Real.pi) by rw [hk, zsmul_eq_mul]; ring, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have ho : addOrderOf ((2 * θ : ℝ) : Turns) = 2 := by rw [e, half_turn_order]
  have := limits_circle (example_turned (2 * θ) hP) hP (example_plain (2 * θ) hP) (addOrderOf_pos_iff.1 (by rw [ho]; norm_num))
  rwa [ho, Nat.cast_ofNat] at this

/-- **An elliptic curve over `𝔽_p`, `p ≥ 5`: a torus if it is ordinary, a circle if it is supersingular.** -/
theorem curve_return {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {k : Type} [Field k] [Finite k] [CharP k p] (hk : Nat.card k = p) (W : WeierstrassCurve k) [W.IsElliptic] :
    ∃ θ : ℝ, (W.traceOfFrobenius : ℝ) = 2 * √(p : ℝ) * Real.cos θ ∧
      (W.traceOfFrobenius ≠ 0 → Nonempty (Turns × AddCircle (Real.log p) ≃ₜ Limits (turning (2 * θ) (Real.log p)))) ∧
      (W.traceOfFrobenius = 0 → Nonempty (AddCircle (2 * Real.log p) ≃ₜ Limits (turning (2 * θ) (Real.log p)))) := by
  obtain ⟨θ, h, -⟩ := RH.FreyStitch.spin_angle (p := p) W
  rw [hk] at h
  have hs : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hp.out.pos)).ne'
  refine ⟨θ, h, fun h0 => (prime_torus hp.out h5 h0 ?_).2, fun h0 => prime_circle hp.out ?_⟩
  · rw [h, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    field_simp
  · rw [h0, Int.cast_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (mul_ne_zero two_ne_zero hs)

/-! ## Ramanujan's `Δ` -/

open RH.DeltaUniverse in
/-- **For `Δ` the turn of `p` closes exactly if `τ(p) = 0`.** -/
theorem delta_never_closes_iff (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) : Irrational (satake_angle p / Real.pi) ↔ RH.Rank16Holonomy.tau p ≠ 0 := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨hK, hf⟩ := flat_iff_right_angle hD hp
  constructor
  · intro hi h0
    have h1 := hf.1 ((K_zero_iff hp).2 h0)
    rw [h1] at hi
    refine hi ⟨1 / 2, ?_⟩
    have := Real.pi_ne_zero
    push_cast; field_simp
  · intro h0
    by_contra hn
    have hsq : (2 * Real.cos (satake_angle p)) ^ 2 = (RH.Rank16Holonomy.tau p : ℝ) ^ 2 / (p : ℝ) ^ 11 := by
      rw [← hK, K, div_pow, ← pow_mul, show 11 * 2 = 2 * 11 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
    -- `τ(p)² = c p¹¹`, so `p⁵` divides `τ(p)` and what is left is the case of weight two
    have hc := RH.ThesisCh6.Characters.rational_satake (q := (RH.Rank16Holonomy.tau p : ℚ) ^ 2 / (p : ℚ) ^ 11) (rational_turn hn) (by rw [hsq]; push_cast; ring)
    obtain ⟨c, hc'⟩ : ∃ c : ℕ, (RH.Rank16Holonomy.tau p : ℚ) ^ 2 / (p : ℚ) ^ 11 = c := by
      rcases hc with h | h | h | h | h
      exacts [⟨0, by rw [h]; norm_num⟩, ⟨1, by rw [h]; norm_num⟩, ⟨2, by rw [h]; norm_num⟩, ⟨3, by rw [h]; norm_num⟩, ⟨4, by rw [h]; norm_num⟩]
    have hpq : (p : ℚ) ^ 11 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have ht : RH.Rank16Holonomy.tau p ^ 2 = c * (p : ℤ) ^ 11 := by rw [div_eq_iff hpq] at hc'; exact_mod_cast hc'
    have hd : ((p : ℤ) ^ 5) ∣ RH.Rank16Holonomy.tau p := (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨c * p, by rw [ht]; ring⟩
    obtain ⟨b, hb⟩ := hd
    have hb2 : b ^ 2 = c * p := by
      have h1 : ((p : ℤ) ^ 10) * b ^ 2 = (p : ℤ) ^ 10 * (c * p) := by rw [hb] at ht; linear_combination ht
      exact mul_left_cancel₀ (pow_ne_zero _ hpz) h1
    have h2 : (2 * Real.cos (satake_angle p)) ^ 2 = (b : ℝ) ^ 2 / p := by
      rw [hsq, hb]; push_cast; field_simp
    rcases angle_closes hp h2 hn with h3 | ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · exact h0 (by rw [hb, h3, mul_zero])
    · rw [RH.Rank16Holonomy.tau_two] at ht hb
      have : (-24 : ℤ) ^ 2 = (((2 : ℕ) : ℤ) ^ 5) ^ 2 * b ^ 2 := by rw [hb]; ring
      rw [h3] at this; norm_num at this
    · rw [RH.Rank16Holonomy.tau_three] at ht hb
      have : (252 : ℤ) ^ 2 = (((3 : ℕ) : ℤ) ^ 5) ^ 2 * b ^ 2 := by rw [hb]; ring
      rw [h3] at this; norm_num at this

open RH.DeltaUniverse in
/-- **Lehmer's conjecture is that the turn of no prime closes.** -/
theorem lehmer_iff_never_closes (hD : RH.Rank16Holonomy.DeligneBound) : RH.PhaseIndependence.LehmerTau ↔ ∀ p : ℕ, p.Prime → Irrational (satake_angle p / Real.pi) :=
  forall₂_congr fun _ hp => (delta_never_closes_iff hD hp).symm

open RH.DeltaUniverse in
/-- **`Δ`'s return is a torus at every prime below `396156469247999`.** -/
theorem delta_torus_below (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) (hlt : p < 396156469247999) :
    Nonempty (Turns × AddCircle (Real.log p) ≃ₜ Limits (turning (2 * satake_angle p) (Real.log p))) := by
  refine torus_occurs (Real.log_pos (by exact_mod_cast hp.one_lt)) ?_
  rw [mul_div_mul_left _ _ two_ne_zero]
  exact (delta_never_closes_iff hD hp).2 (RH.LehmerClasses.lehmer_lt_396156469247999 hp hlt)

/-! ## The factor and the hole -/

/-- **The factor of the turn is the symmetric square's, from the count of points alone.** -/
theorem frobenius_factor {θ : ℝ} {b p : ℝ} (h : (2 * Real.cos θ) ^ 2 = b ^ 2 / p) (X : ℂ) : (1 - X • turnBy θ).det = (1 - X) * (1 - ((b ^ 2 / p - 2 : ℝ) : ℂ) * X + X ^ 2) := by
  have h1 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) = ((2 * Real.cos θ : ℝ) : ℂ) := by rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
  rw [turn_det, ← h]
  obtain ⟨u, hu⟩ : ∃ u, u = Complex.exp (θ * Complex.I) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = Complex.exp (-(θ * Complex.I)) := ⟨_, rfl⟩
  rw [← hu, ← hv] at h1 h2 ⊢
  rw [Complex.ofReal_sub, Complex.ofReal_pow, ← h2, Complex.ofReal_ofNat]
  linear_combination (1 - X) * (X ^ 2 * (u * v + 1) + 2 * X) * h1

open RH.HoleComplexTime RH.KerrComplexTime in
/-- **Every prime is the step of a hole**: a Kerr hole whose light is itself and `p` times larger after each turn. -/
theorem prime_hole {p : ℕ} (hp : p.Prime) : ∃ M a : ℝ, 0 < a ∧ a < M ∧ ∀ (ρ : ℝ) (t : ℂ), ray (kp M a) (omp M a) ρ (t + (2 * Real.pi / omp M a : ℝ)) = p * ray (kp M a) (omp M a) ρ t := by
  obtain ⟨M, a, h1, h2, h3⟩ := every_step_occurs (s := p) (by exact_mod_cast hp.one_lt)
  refine ⟨M, a, h1, h2, fun ρ t => ?_⟩
  rw [ray_turn (RH.PenroseFigures.omp_pos'' M h1).ne', h3, Complex.ofReal_natCast]

end RH.LightVortex

end

#print axioms RH.LightVortex.angle_closes
#print axioms RH.LightVortex.prime_torus
#print axioms RH.LightVortex.prime_circle
#print axioms RH.LightVortex.curve_return
#print axioms RH.LightVortex.delta_never_closes_iff
#print axioms RH.LightVortex.lehmer_iff_never_closes
#print axioms RH.LightVortex.delta_torus_below
#print axioms RH.LightVortex.frobenius_factor
#print axioms RH.LightVortex.prime_hole
