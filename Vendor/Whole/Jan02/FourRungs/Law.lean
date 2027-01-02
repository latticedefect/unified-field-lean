import Vendor.Whole.Jan01.SchrodingerJoin.Interference
import Vendor.Whole.Dec25.AbcStacking.ColourStack

/-!
# One law of interference, and the speed of light is its other sign

Tom, 2027-01-02: "chase all the possible ways we really are just seeing wave interferences for the physics", "we know the patterns for relativity and now lets do interferences".

**What the tree had**, used by name. Two ways to one place have a third term (`RH.SchrodingerJoin.two_ways`), and two waves make fringes along the difference of their momenta (`RH.SchrodingerJoin.fringes`, join 835). The crystal of light with its interval (`RH.ColourStack.interval`). For two endomorphisms of a curve the interval is `4 deg φ deg ψ − t²` and is never negative (`RH.NightLight.CurveBody.never_faster`). No theorem had the two for one object.

`third N x y = N(x + y) − N x − N y` for any strength `N` that is a quadratic form.

* **`three_ways`**: three ways interfere in pairs and in no other way. So a strength that is a square has no term of the third order; this is the rule that Sorkin's experiments with three slits test.
* **`visibility_le`**: if no strength is negative, `third² ≤ 4 N x N y`: the fringes are never deeper than full.
* **`ways_causal`**: for a strength in whole numbers that is the same as: the displacement `(N(x + y), N x, N y)` of the crystal of light is not faster than light. The interval is four times the product of the strengths less the square of the third term (`ways_interval`). So every pair of ways is a body, and it is light exactly when its fringes are full.
* **`two_lights`**: two rays of light `k`, `l` have together the squared mass `|k − l|² − (ω_k − ω_l)²`, which is `2(ω_k ω_l − k·l)`: each alone has none, so **all of it is the third term**. `two_lights_nonneg`: it is never negative.
* **`mass_is_fringes`**: that is the wave number of their fringes, squared, less the square of their rate. So the pattern of two rays of light is `2 + 2 cos` of a phase whose wave vector has the length of the pair's mass: where the pair is at rest the fringes stand still, `2π/M` apart.

**What it teaches.** Interference and relativity are one identity, the third term of a quadratic form. Where the form has one sign the third term is bounded, and that bound is causality in the crystal; where it has the Lorentz signs it is the mass that two lights make.

**Triviality check.** `visibility_le` is Cauchy and Schwarz; `two_lights` is the square written out. That two photons have a mass is in every textbook. What is joined is that the tree's fringes have it for their wave number, and that the bound on fringes is the crystal's causality for every quadratic form and not only for a curve.

**What it is not.** `ħ = c = 1`. That light comes in whole quanta is not used.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open Matrix RH.SchrodingerJoin RH.ThesisCh10.Continuum

/-! ## 1. The third term of any strength -/

section Law

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (N : QuadraticForm R M)

/-- The third term of two ways. -/
def third (x y : M) : R := QuadraticMap.polar N x y

/-- **Two ways.** -/
theorem ways_add (x y : M) : N (x + y) = N x + N y + third N x y := QuadraticMap.map_add _ _ _

/-- **Three ways interfere only in pairs.** -/
theorem three_ways (x y z : M) : N (x + y + z) = N x + N y + N z + third N x y + third N y z + third N x z := by
  rw [ways_add, ways_add, third, third, third, third, QuadraticMap.polar_add_left]; ring

/-- The two ways `x` and `−y`: the third term changes its sign. -/
theorem ways_sub (x y : M) : N (x - y) = N x + N y - third N x y := by
  rw [sub_eq_add_neg, ways_add, third, QuadraticMap.polar_neg_right, QuadraticMap.map_neg, third]; ring

theorem comb (x y : M) (a b : R) : N (a • x + b • y) = a ^ 2 * N x + a * b * third N x y + b ^ 2 * N y := by
  rw [ways_add, third, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.map_smul, QuadraticMap.map_smul, third]
  simp only [smul_eq_mul]; ring

end Law

section Order

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] {N : QuadraticForm R M}

/-- **Fringes are never deeper than full.** -/
theorem visibility_le (h : ∀ x, 0 ≤ N x) (x y : M) : third N x y ^ 2 ≤ 4 * N x * N y := by
  have half : ∀ x y : M, 0 < N x → third N x y ^ 2 ≤ 4 * N x * N y := fun x y hx => by
    have c := h ((-third N x y) • x + (2 * N x) • y)
    rw [comb] at c
    have c2 : 0 ≤ N x * (4 * N x * N y - third N x y ^ 2) := by linarith
    linarith [nonneg_of_mul_nonneg_right c2 hx]
  rcases (h x).eq_or_lt with hx | hx
  · rcases (h y).eq_or_lt with hy | hy
    · have a := h (x + y)
      have b := h (x - y)
      rw [ways_add, ← hx, ← hy] at a
      rw [ways_sub, ← hx, ← hy] at b
      have : third N x y = 0 := by linarith
      rw [this, ← hx]; simp
    · have := half y x hy
      rw [third, QuadraticMap.polar_comm] at this
      rw [third]; linarith
  · exact half x y hx

end Order

section Crystal

open RH.ColourStack

variable {M : Type*} [AddCommGroup M] {N : QuadraticForm ℤ M}

/-- Two ways as a displacement in the crystal of light: the strength of both, and of each. -/
def waysBody (N : QuadraticForm ℤ M) (x y : M) : Disp := ![N (x + y), N x, N y]

/-- **The interval of two ways** is four times the product of their strengths less the square of the third term. -/
theorem ways_interval (x y : M) : interval (waysBody N x y) = 4 * N x * N y - third N x y ^ 2 := by
  simp only [interval, waysBody, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ways_add]; ring

/-- **No two ways are faster than light.** -/
theorem ways_causal (h : ∀ x, 0 ≤ N x) (x y : M) : 0 ≤ interval (waysBody N x y) := by
  rw [ways_interval]; linarith [visibility_le h x y]

/-- **They are light exactly when the fringes are full.** -/
theorem ways_light_iff (x y : M) : interval (waysBody N x y) = 0 ↔ third N x y ^ 2 = 4 * N x * N y := by
  rw [ways_interval, sub_eq_zero, eq_comm]

end Crystal

/-! ## 2. Two rays of light -/

/-- The energy of light of momentum `k`. -/
def light (k : K) : ℝ := √(nsq k)

theorem nsq_nonneg (k : K) : 0 ≤ nsq k := by
  simp only [nsq, dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem light_sq (k : K) : light k ^ 2 = nsq k := Real.sq_sqrt (nsq_nonneg k)

/-- The squared mass of two rays of light together: the energy squared less the momentum squared. -/
def pairMassSq (k l : K) : ℝ := (light k + light l) ^ 2 - nsq (k + l)

theorem nsq_add (k l : K) : nsq (k + l) = nsq k + nsq l + 2 * (k ⬝ᵥ l) := by
  simp only [nsq, add_dotProduct, dotProduct_add, dotProduct_comm l k]; ring

theorem nsq_sub (k l : K) : nsq (k - l) = nsq k + nsq l - 2 * (k ⬝ᵥ l) := by
  simp only [nsq, sub_dotProduct, dotProduct_sub, dotProduct_comm l k]; ring

/-- **The mass of two rays of light is all third term**, and it is what the difference of their momenta has more than that of their energies. -/
theorem two_lights (k l : K) : pairMassSq k l = 2 * (light k * light l - k ⬝ᵥ l) ∧ pairMassSq k l = nsq (k - l) - (light k - light l) ^ 2 := by
  have h1 := light_sq k
  have h2 := light_sq l
  constructor
  · rw [pairMassSq, nsq_add, ← h1, ← h2]; ring
  · rw [pairMassSq, nsq_add, nsq_sub, ← h1, ← h2]; ring

theorem two_lights_nonneg (k l : K) : 0 ≤ pairMassSq k l := by
  have c : (k ⬝ᵥ l) ^ 2 ≤ nsq k * nsq l := by
    simp only [nsq, dotProduct, ← sq]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h : k ⬝ᵥ l ≤ light k * light l := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    rw [mul_pow, light_sq, light_sq]; exact c
  rw [(two_lights k l).1]; linarith

/-- **The fringes of two rays of light carry their mass**: the pattern is `2 + 2 cos (q·x − νt)`, and `|q|² − ν²` is the squared mass of the two. -/
theorem mass_is_fringes (k l : K) : ∃ (q : K) (ν : ℝ), (∀ (t : ℝ) (x : K), ‖wave light t x k + wave light t x l‖ ^ 2 = 2 + 2 * Real.cos (q ⬝ᵥ x - t * ν)) ∧ nsq q - ν ^ 2 = pairMassSq k l :=
  ⟨k - l, light k - light l, fun t x => fringes light t x k l, (two_lights k l).2.symm⟩

/-- **Where the pair is at rest the fringes stand still**, and their wave number is the mass: for `l = −k` the pattern does not move, and its wave number squared is `M²`, `M = 2ω`. -/
theorem fringes_at_rest (k : K) : (∀ (t : ℝ) (x : K), ‖wave light t x k + wave light t x (-k)‖ ^ 2 = 2 + 2 * Real.cos (((2 : ℝ) • k) ⬝ᵥ x)) ∧
    nsq ((2 : ℝ) • k) = pairMassSq k (-k) ∧ pairMassSq k (-k) = (2 * light k) ^ 2 := by
  have e : light (-k) = light k := by simp [light, nsq]
  have d : k - -k = (2 : ℝ) • k := by rw [sub_neg_eq_add, two_smul]
  have h := (two_lights k (-k)).2
  rw [e, sub_self, d] at h
  refine ⟨fun t x => ?_, by rw [h]; ring, ?_⟩
  · rw [fringes, e, sub_self, mul_zero, sub_zero, d]
  · rw [pairMassSq, e, add_neg_cancel]; simp [nsq]; ring

end RH.FourRungs

#print axioms RH.FourRungs.three_ways
#print axioms RH.FourRungs.visibility_le
#print axioms RH.FourRungs.ways_causal
#print axioms RH.FourRungs.ways_light_iff
#print axioms RH.FourRungs.two_lights
#print axioms RH.FourRungs.two_lights_nonneg
#print axioms RH.FourRungs.mass_is_fringes
#print axioms RH.FourRungs.fringes_at_rest
