import Vendor.Whole.Dec29.TrappedLight.TrappedWave
import Vendor.Whole.Dec24.PrimeLayer.SatoTate
import Vendor.Whole.Dec29.PentagonFour.WickDefect

/-!
# What ties a wave's latitudes from prime to prime: a clock for a beam, a field for the magic angle, and for the table's waves only the swap and Haar's statistics

Tom, 2026-12-29: "Tie the primes", "Look for what links one wave's latitudes across primes; this is the open part"; "look at the magic vs the wick".

`TrappedWave.lean`: at each prime `p` a Hecke wave lights the prime's ergosphere with one bit of light at the latitude `θ_p`, `λ_p = 2√p cos θ_p`; a beam from far away lights every prime by one clock, a wave of the table does not (`no_single_ray`). What then ties `θ_2, θ_3, θ_5, …`?

**What the tree had**, used here by name. Hecke's recursion fixes the powers of one prime: `b(p^k) = χ_k(θ_p)` (`RH.PrimeLayer.hecke_pow_eq_su2Char`). The wave's `L`-function: its Euler product is its Dirichlet series, and `Λ(w) = ∫ ∂_xψ(iy) y^{w−1} dy`, the wave seen along the axis of the table, is entire with `Λ(w) = −Λ(2 − w)` (`RH.BilliardBound.HeckeWave.lambda`, `fe`). The local characters never glue
to one character of `ℚ` (`no_global_character`). The Wick angle `wickAngle q = gd(½ log q) = 2 arctan √q − π/2` and the magic angle `arctan √2` (`WickAngle`); the magic angle is the argument of `1 + √−2` and `(1 + √−2)⁵ = 1 − 11√−2` (`RH.PentagonFour.magic_arg`, `magic_five`). Under Ramanujan's bound the mean of `χ_2(θ_p)` over the primes is `0` (`RH.PrimeLayer.stMoment_two`); Weyl's orthogonality for Haar's measure
on `SU(2)` (`RH.HeckeAngleLaw.integral_su2Char_haar`); and, on constantterm/gln's named statements, the primes sample Haar's measure and Wilson's law (`RH.GLnGalois.haar_of_wave`, `wilson_of_wave`).

**1. Nothing local ties two primes.** **`latitudes_free`**: every choice of latitudes, one at each prime, gives coefficients that obey all of Hecke's relations. With the tree's `hecke_pow_eq_su2Char` the powers of each prime are fixed by its own latitude, and nothing else is: whatever ties two primes is global.

**2. The Wick angle belongs to the prime.** **`wick_triangle`**: it is the angle of a right triangle with the legs `2√q`, Ramanujan's edge, and `q − 1`, and the long side `q + 1`, the vacuum. **`wick_is_doubled`**: it is twice the argument of `1 + √−q`, whose norm is the vacuum `q + 1`, less a right angle.

**3. A beam is a clock on the Wick rapidities.** **`beam_clock`**: the light `y^σ` has at every prime the latitude `(2σ − 1) i` times the rapidity `½ log p`, and the prime's Wick angle is the Gudermannian of that same rapidity. **`clock_rate`**: the rate is real exactly for trapped light, and is `± i` for the vacuum: there the latitude is the Wick rotation of the rapidity. One number ties all primes.

**4. The magic angle belongs to a field, and is a latitude.** **`cm_latitude`**: for `ℓ = a² + 2b²` the value `2a` is within Ramanujan's bound and is `2√ℓ cos θ` at the argument `θ` of `a + b√−2`: the latitudes of the wave with complex multiplication by `ℚ(√−2)` (a weight-two form, up to the sign of its coefficient). **`cm_latitudes_add`**: they add, as arguments do: a character of the ideals of `ℤ[√−2]`. **`magic_is_latitude`**: its latitude at `3` is the magic angle, and the Wick angle of
the prime `2` is twice it less a right angle; at `q = 2` the vacuum `3` is itself a prime that splits in `ℚ(√−2)`. The tree's `magic_five` is that five times this latitude comes within `arccos(3^{−5/2})` of a right angle.

**5. What does tie the table's waves.** The swap: `Λ` is entire and `Λ(w) = −Λ(2 − w)` (`HeckeWave.fe`), one identity for all primes and the infinite place together. And the statistics: **`sky_turns_haar`**: the bit of light at `p` turns Penrose's sky by `ω = 2θ_p`; under Ramanujan's bound the mean of `cos ω` over the primes is `−½`, its mean under Haar's measure on `SU(2)`, the measure of the tree's lattice gauge theory at `β = 0`. All the moments are `RH.GLnGalois.haar_of_wave`, on named statements.

**What it teaches.** The Wick angle is the prime's own, fixed by `p`; the magic angle is a latitude, belonging to a field. Latitudes can be tied in two ways: by a clock, a character of `ℚ`, which runs on the Wick rapidities; or by a field, a character of its ideals, as the magic angle's latitudes add in `ℤ[√−2]`. A wave of the table has the first in no form (`no_global_character`), and at level one it cannot have the second, since complex multiplication needs a level divisible by the field's discriminant (known, not proved here). What is left ties the primes the way the links of
`SU(2)` gauge theory are tied at infinite temperature: one global symmetry, the swap, and Haar's statistics, with no rule from one prime to the next. That is the open part: no rule is known, and the swap and the statistics may be all there is.

**Triviality check.** `latitudes_free` is that Euler products are free; `wick_triangle` is `(2√q)² + (q − 1)² = (q + 1)²`; `cm_latitude` is `|a + b√−2|² = a² + 2b²`; `sky_turns_haar` composes `stMoment_two` with Weyl's orthogonality. The content is the comparison of the three kinds of tie, each in the tree's own terms.

**What is not here.** That level-one waves have no complex multiplication; the law of a wave's latitudes at pairs of primes; Ramanujan's bound; that a beam's turns are spread evenly, which is the prime number theorem with `ζ(1 + it) ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TrappedLight

open Complex Set Filter Topology
open RH.BoostRotation (su2Char su2Char_zero su2Char_one su2Char_succ_succ)
open WickAngle (wickAngle magicAngle gd)

/-! ## 1. Nothing local ties two primes -/

/-- Coefficients made from latitudes chosen freely at every prime: at `n = ∏ p^k` the product of the characters `χ_k(θ_p)`. -/
def freeCoeff (θ : ℕ → ℝ) (n : ℕ) : ℂ := n.factorization.prod fun p k => ((su2Char k (θ p) : ℝ) : ℂ)

theorem freeCoeff_mul (θ : ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) : freeCoeff θ (m * n) = freeCoeff θ m * freeCoeff θ n := by
  unfold freeCoeff
  rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index_of_disjoint (by rw [Nat.support_factorization, Nat.support_factorization]; exact h.disjoint_primeFactors)]

theorem freeCoeff_pow (θ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) : freeCoeff θ (p ^ k) = ((su2Char k (θ p) : ℝ) : ℂ) := by
  unfold freeCoeff
  rw [hp.factorization_pow, Finsupp.prod_single_index (by simp [su2Char_zero])]

/-- **Hecke's relations tie the powers of one prime and nothing else**: for every choice of latitudes, one at each prime, the coefficients `freeCoeff θ` obey all of Hecke's relations, with `b(p) = 2 cos θ_p`. With `hecke_pow_eq_su2Char` of the tree the powers of a prime are fixed by its latitude: what ties two primes is not local. -/
theorem latitudes_free (θ : ℕ → ℝ) : RH.BilliardBound.HeckeRec (freeCoeff θ) ∧ ∀ p : ℕ, p.Prime → freeCoeff θ p = ((2 * Real.cos (θ p) : ℝ) : ℂ) := by
  have hb : ∀ p : ℕ, p.Prime → freeCoeff θ p = ((2 * Real.cos (θ p) : ℝ) : ℂ) := fun p hp => by
    rw [← su2Char_one, ← freeCoeff_pow θ hp 1, pow_one]
  refine ⟨⟨by simp [freeCoeff], fun p hp n hn => ?_⟩, hb⟩
  obtain ⟨k, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hm0 : m ≠ 0 := fun h => by simp [h] at hn
  have hcop : ∀ j : ℕ, (p ^ j).Coprime m := fun j => Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hpj : ∀ j : ℕ, p ^ j ≠ 0 := fun j => pow_ne_zero j hp.ne_zero
  have e1 : p * (p ^ k * m) = p ^ (k + 1) * m := by ring
  rw [e1, freeCoeff_mul θ (hpj _) hm0 (hcop _), freeCoeff_mul θ (hpj _) hm0 (hcop _), freeCoeff_pow θ hp, freeCoeff_pow θ hp, hb p hp]
  rcases k with _ | j
  · have hnd : ¬p ∣ p ^ 0 * m := by simpa using hpm
    rw [if_neg hnd, su2Char_zero, su2Char_one]; push_cast; ring
  · have hd : p ∣ p ^ (j + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p j.succ_ne_zero) m
    have e2 : p ^ (j + 1) * m / p = p ^ j * m := by
      rw [pow_succ, mul_comm (p ^ j) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [if_pos hd, e2, freeCoeff_mul θ (hpj _) hm0 (hcop _), freeCoeff_pow θ hp, show j + 1 + 1 = j + 2 by ring, su2Char_succ_succ]
    push_cast; ring

/-! ## 2. The Wick angle of a prime -/

/-- **The Wick angle of `q` is the angle of a right triangle** whose legs are Ramanujan's edge `2√q` and `q − 1` and whose long side is the vacuum `q + 1`. -/
theorem wick_triangle {q : ℝ} (hq : 0 < q) :
    (2 * √q) ^ 2 + (q - 1) ^ 2 = (q + 1) ^ 2 ∧ ‖((2 * √q : ℝ) : ℂ) + ((q - 1 : ℝ) : ℂ) * I‖ = q + 1 ∧ arg (((2 * √q : ℝ) : ℂ) + ((q - 1 : ℝ) : ℂ) * I) = wickAngle q := by
  have hs := Real.sq_sqrt hq.le
  have h1 : (2 * √q) ^ 2 + (q - 1) ^ 2 = (q + 1) ^ 2 := by rw [mul_pow, hs]; ring
  have h2 : ‖((2 * √q : ℝ) : ℂ) + ((q - 1 : ℝ) : ℂ) * I‖ = q + 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
    rw [h1, Real.sqrt_sq (by linarith)]
  refine ⟨h1, h2, ?_⟩
  rw [Complex.arg_of_re_nonneg (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_zero, add_zero]; positivity), h2, WickAngle.wickAngle_eq_arcsin hq]
  try simp

/-- **The Wick angle is the doubled argument of the photon's own number**: `1 + √−q` has the norm `q + 1`, the vacuum, and its square is `i` times the triangle's side; so `wickAngle q = 2 arg(1 + √−q) − π/2`. At `q = 2` the argument is the magic angle (`RH.PentagonFour.magic_arg`). -/
theorem wick_is_doubled {q : ℝ} (hq : 0 < q) :
    normSq (1 + ((√q : ℝ) : ℂ) * I) = q + 1 ∧ (1 + ((√q : ℝ) : ℂ) * I) ^ 2 = I * (((2 * √q : ℝ) : ℂ) + ((q - 1 : ℝ) : ℂ) * I) ∧
      arg (1 + ((√q : ℝ) : ℂ) * I) = Real.arctan √q ∧ wickAngle q = 2 * arg (1 + ((√q : ℝ) : ℂ) * I) - Real.pi / 2 := by
  have hs := Real.sq_sqrt hq.le
  have harg : arg (1 + ((√q : ℝ) : ℂ) * I) = Real.arctan √q := by
    have hn : ‖1 + ((√q : ℝ) : ℂ) * I‖ = √(1 + √q ^ 2) := by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
    rw [Complex.arg_of_re_nonneg (by simp), hn, Real.arctan_eq_arcsin]
    simp
  have hq2 : (((√q : ℝ) : ℂ)) ^ 2 = (q : ℂ) := by rw [← ofReal_pow, hs]
  refine ⟨by rw [normSq_apply]; simp; nlinarith [hs], by push_cast; linear_combination I ^ 2 * hq2 + I_sq, harg, ?_⟩
  rw [harg, WickAngle.wickAngle_eq_arctan hq]

/-! ## 3. The clock: one beam ties every prime to its Wick rapidity -/

/-- **A beam ties all primes by one number**: the light `y^σ` has at every prime `p` the latitude `(2σ − 1) i` times the rapidity `½ log p`, whose Gudermannian is the prime's Wick angle. -/
theorem beam_clock (σ : ℂ) {p : ℝ} (hp : 0 < p) : RH.LightCone.lam p σ = 2 * ((√p : ℝ) : ℂ) * Complex.cos (((2 * σ - 1) * I) * ((Real.log p / 2 : ℝ) : ℂ)) ∧ gd (Real.log p / 2) = wickAngle p := by
  refine ⟨?_, rfl⟩
  rw [latitude hp, show ((2 * σ - 1) * I) * ((Real.log p / 2 : ℝ) : ℂ) = ((σ - 1 / 2) * (Real.log p : ℝ)) * I by push_cast; ring, Complex.cos_mul_I]

/-- **The rate of the clock is real exactly for trapped light**, and for the vacuum it is `± i`: free light's latitude is the Wick rotation of the rapidity. -/
theorem clock_rate (σ : ℂ) : (((2 * σ - 1) * I).im = 0 ↔ Trapped σ) ∧ (σ = 0 → (2 * σ - 1) * I = -I) ∧ (σ = 1 → (2 * σ - 1) * I = I) := by
  refine ⟨?_, fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  rw [trapped_iff]; simp; constructor <;> intro h <;> linarith

/-! ## 4. The magic: latitudes that add -/

/-- **A latitude of the field `ℚ(√−2)`**: for whole numbers with `ℓ = a² + 2b²`, `a > 0`, the value `2a` is within Ramanujan's bound at `ℓ` and is `2√ℓ cos θ` at the argument `θ` of `a + b√−2`. These are the latitudes of the wave with complex multiplication by `ℚ(√−2)` at the primes that split there. -/
theorem cm_latitude (a b : ℤ) (ha : 0 < a) :
    ((2 * a : ℤ) : ℝ) ^ 2 ≤ 4 * ((a ^ 2 + 2 * b ^ 2 : ℤ) : ℝ) ∧
      ((2 * a : ℤ) : ℝ) = 2 * √((a ^ 2 + 2 * b ^ 2 : ℤ) : ℝ) * Real.cos (arg ((a : ℂ) + (b : ℂ) * ((√2 : ℝ) : ℂ) * I)) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hz : (a : ℂ) + (b : ℂ) * ((√2 : ℝ) : ℂ) * I ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hn : ‖(a : ℂ) + (b : ℂ) * ((√2 : ℝ) : ℂ) * I‖ = √((a ^ 2 + 2 * b ^ 2 : ℤ) : ℝ) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp; rw [mul_pow, h2]; ring_nf
  have hpos : 0 < √((a ^ 2 + 2 * b ^ 2 : ℤ) : ℝ) := Real.sqrt_pos.2 (by push_cast; positivity)
  refine ⟨by push_cast; nlinarith [sq_nonneg (b : ℝ)], ?_⟩
  rw [Complex.cos_arg hz, hn]; simp; field_simp

/-- **Latitudes of `ℚ(√−2)` add**: the latitude of a product is the sum of the latitudes, as angles. A character, of the ideals of `ℤ[√−2]`. -/
theorem cm_latitudes_add {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : (arg (x * y) : Real.Angle) = arg x + arg y := Complex.arg_mul_coe_angle hx hy

/-- **The magic angle is the latitude at 3**, of `1 + √−2`; and the Wick angle of the prime 2 is twice it less a right angle. -/
theorem magic_is_latitude : arg (1 + ((√2 : ℝ) : ℂ) * I) = magicAngle ∧ wickAngle 2 = 2 * arg (1 + ((√2 : ℝ) : ℂ) * I) - Real.pi / 2 ∧
    ((2 : ℤ) : ℝ) = 2 * √(3 : ℝ) * Real.cos magicAngle := by
  have h := wick_is_doubled (q := 2) two_pos
  have hm : arg (1 + ((√2 : ℝ) : ℂ) * I) = magicAngle := h.2.2.1
  refine ⟨hm, h.2.2.2, ?_⟩
  have hc := (cm_latitude 1 1 one_pos).2
  norm_num at hc
  rw [← hm]; push_cast at hc ⊢; linarith

/-! ## 5. The table's own tie -/

/-- **The turns of the sky at the primes are spread as a randomly turned sky's.** `ω = 2θ_p` is the angle by which the wave's bit of light at `p` turns Penrose's sky (`RH.PenroseSky.boost_sky`, `ramanujan_iff_sky_turns`). Under Ramanujan's bound at every prime, the mean of `cos ω` over the primes is `−½`, which is its mean over Haar's measure on `SU(2)`, the measure of the tree's lattice gauge theory at `β = 0`. -/
theorem sky_turns_haar {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : RH.BilliardBound.HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    Tendsto (RH.PrimeLayer.angleMean lam fun θ => Real.cos (2 * θ)) (𝓝[>] 1) (𝓝 (-1 / 2)) ∧ ∫ θ in (0 : ℝ)..Real.pi, Real.cos (2 * θ) * RH.HeckeAngleLaw.haar θ = -1 / 2 := by
  have e : ∀ θ : ℝ, Real.cos (2 * θ) = (su2Char 2 θ - su2Char 0 θ) / 2 := fun θ => by
    have := su2Char_succ_succ 0 θ
    rw [su2Char_one, su2Char_zero] at this
    rw [this, su2Char_zero, Real.cos_two_mul]; ring
  constructor
  · have h2 := RH.PrimeLayer.stMoment_two h hcone
    have h0 := (RH.PrimeLayer.stGood_zero (lam := lam)).2
    have ht := (h2.sub h0).div_const 2
    rw [show ((0 : ℝ) - ∫ θ in (0 : ℝ)..Real.pi, su2Char 0 θ * RH.HeckeAngleLaw.haar θ) / 2 = -1 / 2 by rw [RH.HeckeAngleLaw.integral_su2Char_haar 0]; norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : (1 : ℝ) < σ := hσ
    obtain ⟨B₂, hB₂⟩ := RH.PrimeLayer.bdd_on_angles (RH.PrimeLayer.continuous_su2Char 2)
    obtain ⟨B₀, hB₀⟩ := RH.PrimeLayer.bdd_on_angles (RH.PrimeLayer.continuous_su2Char 0)
    simp only [e]
    rw [show (fun θ => (su2Char 2 θ - su2Char 0 θ) / 2) = fun θ => 2⁻¹ * (su2Char 2 θ - su2Char 0 θ) by funext θ; ring,
      RH.PrimeLayer.angleMean_const_mul, RH.PrimeLayer.angleMean_sub hB₂ hB₀ hσ']
    ring
  · simp only [e]
    have i2 := RH.HeckeAngleLaw.integral_su2Char_haar 2
    have i0 := RH.HeckeAngleLaw.integral_su2Char_haar 0
    simp only [show (2 : ℕ) ≠ 0 by norm_num, if_false, if_true] at i2 i0
    have c2 : Continuous fun θ => su2Char 2 θ * RH.HeckeAngleLaw.haar θ := (RH.PrimeLayer.continuous_su2Char 2).mul RH.PrimeLayer.continuous_haar
    have c0 : Continuous fun θ => su2Char 0 θ * RH.HeckeAngleLaw.haar θ := (RH.PrimeLayer.continuous_su2Char 0).mul RH.PrimeLayer.continuous_haar
    rw [show (fun θ => (su2Char 2 θ - su2Char 0 θ) / 2 * RH.HeckeAngleLaw.haar θ) = fun θ => 2⁻¹ * (su2Char 2 θ * RH.HeckeAngleLaw.haar θ - su2Char 0 θ * RH.HeckeAngleLaw.haar θ) by funext θ; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c0.intervalIntegrable _ _), i2, i0]
    norm_num

end RH.TrappedLight

end
