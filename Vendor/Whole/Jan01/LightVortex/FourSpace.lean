import Vendor.Whole.Jan01.LightVortex.OneClock
import Vendor.Whole.Dec25.PenroseSky.Sky
import Vendor.Whole.Jan01.EightReflection.FourTwice
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# A return is a motion of four-dimensional space-time, and one such space carries all the primes

Tom, 2027-01-01: "we have why 4 dimeiosns". A return is a scale and a turn. A scale needs a plane to act in, time and one direction; a turn needs another plane. Two and two are four. This is `RH.PenroseSky.boost z`, `z = η + iθ`: a boost along an axis by `η` and a turn about it by `θ`, on the events
`(t, x, y, z)` as Hermitian matrices, whose determinant is the interval.

* **`curve_moves`**: for an elliptic curve over `𝔽_p` the return of the prime, `log p` and `2θ_p`, is the Lorentz map of the spin matrix `diag(α, α⁻¹)`, where `α` is the eigenvalue of Frobenius. So Frobenius is a spinor, and what it does to space-time is the return.
* **`carry`**, `carry_mul`, `carry_scale`, `carry_injective`: the motions of all the primes commute, and so every whole number `n ≥ 1` moves the one four-dimensional space-time, by the scale `log n` and the turns of its primes added; different numbers move it differently. **All primes, one space of four dimensions.**
* **`star_euler`**: the sum over all these motions of one star is Euler's product, with one factor for the motion of each prime.
* **`one_turn`**: among the vacuum holes of `RH.LightVortex.prime_spacetime`, in `2 + 2n` dimensions with `n` planes of spin, empty space carries waves and the equation of gravity has one empty space (`RH.EightReflection.OneGravity`) exactly for `n = 1`: one plane of spin, one turn, one return.
* **`two_fill_the_sky`**: two primes are enough to carry one star arbitrarily near every point of the sky, if the logarithms and the angles have no relation (`OAILogIndependence`). **`delta_fills_the_sky`**: for Ramanujan's `Δ` and any two primes below 20, on that statement alone.

**What it teaches.** `OneClock.lean` gave each prime its own planes and needed more dimensions for more primes. That was the torus, where the phases are kept apart. In space-time itself they are not apart: they are motions of the same four dimensions, one after the other, as `n` is a product.

**Triviality check.** `boost_event` is the tree's; `carry_mul` is unique factorisation; `star_euler` is Mathlib's Euler product for a completely multiplicative function; `one_turn` is `only_four_all` at `2 + 2n`. `two_fill_the_sky` is Kronecker's theorem for whole-number times, drawn from `late_sequence`, with the algebraic independence of five logarithms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set RH.PenroseSky RH.PhaseIndependence

/-! ## 1. The return of a prime -/

/-- **Motions one after the other add their scales and their turns.** -/
theorem boost_mul (z w : ℂ) : boost z * boost w = boost (z + w) := by
  have e1 : (z + w) / 2 = z / 2 + w / 2 := by ring
  have e2 : -((z + w) / 2) = -(z / 2) + -(w / 2) := by ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boost, Matrix.mul_apply, Fin.sum_univ_two, e1, neg_add, Complex.exp_add, mul_comm]

theorem boost_zero : boost 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boost]

/-- The return of a prime as a complex rapidity: the scale `log p` and the turn `2θ`. -/
def step (p : ℕ) (θ : ℝ) : ℂ := (Real.log p : ℝ) + Complex.I * (2 * θ : ℝ)

/-- **The motion of a prime is that of the spin matrix of `α = √p e^{iθ}`.** -/
theorem boost_step {p : ℕ} (hp : 0 < p) (θ : ℝ) : boost (step p θ) = !![(√(p : ℝ) : ℝ) * Complex.exp (θ * Complex.I), 0; 0, ((√(p : ℝ) : ℝ) * Complex.exp (θ * Complex.I))⁻¹] := by
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : Complex.exp (step p θ / 2) = (√(p : ℝ) : ℝ) * Complex.exp (θ * Complex.I) := by
    have e : step p θ / 2 = ((Real.log p / 2 : ℝ) : ℂ) + θ * Complex.I := by rw [step]; push_cast; ring
    rw [e, Complex.exp_add, ← Complex.ofReal_exp, ← Real.log_sqrt h0.le, Real.exp_log (Real.sqrt_pos.2 h0)]
  rw [boost, Complex.exp_neg, h1]

/-- **Frobenius is a spinor of four-dimensional space-time.** For an elliptic curve over `𝔽_p` there is an eigenvalue `α` of Frobenius, `α + ᾱ` its trace and `αᾱ = p`, and the spin matrix `diag(α, α⁻¹)` moves the events `(t, x, y, z)` by a boost of `log p` along an axis and a turn by `2θ` about it, `α = √p e^{iθ}`. -/
theorem curve_moves {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (hk : Nat.card k = p) (W : WeierstrassCurve k) [W.IsElliptic] :
    ∃ (α : ℂ) (θ : ℝ), α + (starRingEnd ℂ) α = W.traceOfFrobenius ∧ α * (starRingEnd ℂ) α = p ∧ α = (√(p : ℝ) : ℝ) * Complex.exp (θ * Complex.I) ∧ boost (step p θ) = !![α, 0; 0, α⁻¹] ∧
      ∀ t x y z : ℝ, move !![α, 0; 0, α⁻¹] (event t x y z) =
        event (Real.cosh (Real.log p) * t + Real.sinh (Real.log p) * z) (Real.cos (2 * θ) * x - Real.sin (2 * θ) * y) (Real.sin (2 * θ) * x + Real.cos (2 * θ) * y) (Real.sinh (Real.log p) * t + Real.cosh (Real.log p) * z) := by
  obtain ⟨α, ha, hs, hm, -⟩ := RH.FreyStitch.spin_circle (p := p) W
  rw [hk] at ha hm
  have e : α = (√(p : ℝ) : ℝ) * Complex.exp (α.arg * Complex.I) := by rw [← ha]; exact (Complex.norm_mul_exp_arg_mul_I α).symm
  have hb : boost (step p α.arg) = !![α, 0; 0, α⁻¹] := by rw [boost_step hp.out.pos, ← e]
  exact ⟨α, α.arg, hs, hm, e, hb, fun t x y z => by rw [← hb]; exact boost_event _ _ _ _ _ _⟩

/-! ## 2. All the primes in one space -/

/-- The scale and the turn of a whole number: those of its primes, added. -/
def total (θ : ℕ → ℝ) (n : ℕ) : ℂ := n.factorization.sum fun p k => k * step p (θ p)

/-- **The motion of four-dimensional space-time by a whole number.** -/
def carry (θ : ℕ → ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := boost (total θ n)

theorem total_mul (θ : ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : total θ (m * n) = total θ m + total θ n := by
  rw [total, Nat.factorization_mul hm hn, Finsupp.sum_add_index'] <;> simp [total, add_mul]

theorem total_prime (θ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : total θ p = step p (θ p) := by
  rw [total, hp.factorization, Finsupp.sum_single_index] <;> simp

theorem carry_mul (θ : ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : carry θ (m * n) = carry θ m * carry θ n := by
  rw [carry, total_mul θ hm hn, carry, carry, boost_mul]

/-- **The scale of `n` is `log n`.** -/
theorem carry_scale (θ : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : (total θ n).re = Real.log n := by
  have h1 : (total θ n).re = n.factorization.sum fun p k => (k : ℝ) * Real.log p := by
    rw [total, Finsupp.sum, Complex.re_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : (step p (θ p)).re = Real.log p := by rw [step, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.I_re, zero_mul, add_zero]
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, e]
  rw [h1]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.cast_prod, Real.log_prod, Finsupp.sum]
  · exact Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- A star at `1` goes to a point at the distance `n`. -/
theorem carry_star (θ : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : ‖sky (carry θ n) 1‖ = n := by
  rw [carry, boost_sky, mul_one, Complex.norm_exp, carry_scale θ hn, Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hn)]

/-- **Different numbers move space-time differently.** -/
theorem carry_injective (θ : ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : carry θ m = carry θ n) : m = n := by
  have h1 := carry_star θ hm
  rw [h, carry_star θ hn] at h1
  exact_mod_cast h1.symm

/-- The star moved by `n`, weighed by `n^{-s}`. -/
def starHom (θ : ℕ → ℝ) (s : ℂ) (hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else sky (carry θ n) 1 * (n : ℂ) ^ (-s)
  map_zero' := if_pos rfl
  map_one' := by simp [carry, total, boost_sky]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn, carry, carry, carry, boost_sky, boost_sky, boost_sky, total_mul θ hm hn, Complex.exp_add, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

/-- **The sum over all whole numbers of one star, moved, is Euler's product**: one factor for the motion of each prime. -/
theorem star_euler (θ : ℕ → ℝ) {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - sky (carry θ p) 1 * ((p : ℕ) : ℂ) ^ (-s))⁻¹) (∑' n : ℕ, if n = 0 then 0 else sky (carry θ n) 1 * (n : ℂ) ^ (-s)) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hsum : Summable fun n => ‖starHom θ s hs0 n‖ := by
    have h1 : Summable fun n : ℕ => 1 / (n : ℝ) ^ (s.re - 1) := Real.summable_one_div_nat_rpow.2 (by linarith)
    refine h1.congr fun n => ?_
    show _ = ‖if n = 0 then (0 : ℂ) else sky (carry θ n) 1 * (n : ℂ) ^ (-s)‖
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl, norm_zero, Nat.cast_zero, Real.zero_rpow (by linarith), div_zero]
    · have h0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [if_neg hn, norm_mul, carry_star θ hn, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re, Real.rpow_neg h0.le, Real.rpow_sub_one h0.ne']
      field_simp
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  refine (h.congr_fun fun p => ?_)
  show (1 - sky (carry θ p) 1 * ((p : ℕ) : ℂ) ^ (-s))⁻¹ = (1 - if (p : ℕ) = 0 then (0 : ℂ) else sky (carry θ p) 1 * ((p : ℕ) : ℂ) ^ (-s))⁻¹
  rw [if_neg p.2.ne_zero]

/-! ## 3. Gravity has room for one turn -/

/-- **One plane of spin.** In the `2 + 2n` dimensions of a vacuum hole with `n ≥ 1` planes of spin, empty space carries waves and the equation of gravity has one empty space exactly for `n = 1`. -/
theorem one_turn {n : ℕ} (hn : 1 ≤ n) {ε : Fin (2 + (n + n)) → ℝ} (hε : ∀ a, ε a * ε a = 1) : RH.EightReflection.OneGravity ε ↔ n = 1 := by
  rw [RH.EightReflection.oneGravity_iff (by omega) hε]; omega

/-! ## 4. Two primes fill the sky -/

theorem circle_near {x : ℕ → ℝ} {A : ℝ} (h : Tendsto (fun n => ((x n : ℝ) : UnitAddCircle)) atTop (𝓝 (A : UnitAddCircle))) : Tendsto (fun n => x n - A - round (x n - A)) atTop (𝓝 0) := by
  have h1 := tendsto_iff_norm_sub_tendsto_zero.1 h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine h1.congr fun n => ?_
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]; rfl

/-- **Kronecker's theorem for whole-number times, for one scale and one turn.** -/
theorem two_steps_fill {a b x y : ℝ} (ha : a ≠ 0) (h : Free ![b / a, (y - b / a * x) / (2 * Real.pi), 1]) : DenseRange fun k : ℤ × ℤ => Complex.exp (k.1 * (a + Complex.I * x) + k.2 * (b + Complex.I * y)) := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have key : ∀ v : ℂ, v ≠ 0 → v ∈ closure (range fun k : ℤ × ℤ => Complex.exp (k.1 * (a + Complex.I * x) + k.2 * (b + Complex.I * y))) := fun v hv => by
    obtain ⟨u, rfl⟩ : ∃ u, v = Complex.exp u := ⟨Complex.log v, (Complex.exp_log hv).symm⟩
    obtain ⟨c, hc⟩ : ∃ c, c = (y - b / a * x) / (2 * Real.pi) := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = u.re / a := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = (u.im - x * A) / (2 * Real.pi) := ⟨_, rfl⟩
    rw [← hc] at h
    obtain ⟨t, -, hl⟩ := late_sequence h ![(A : UnitAddCircle), (B : UnitAddCircle), ((0 : ℝ) : UnitAddCircle)]
    have l0 := circle_near (A := A) (tendsto_pi_nhds.1 hl 0)
    have l1 := circle_near (A := B) (tendsto_pi_nhds.1 hl 1)
    have l2 := circle_near (A := 0) (tendsto_pi_nhds.1 hl 2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, sub_zero] at l0 l1 l2
    -- the whole number nearest to the time, and what is left over
    obtain ⟨m, hm⟩ : ∃ m : ℕ → ℤ, ∀ n, m n = round (t n) := ⟨_, fun _ => rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ → ℤ, ∀ n, j n = -round (b / a * t n - A) := ⟨_, fun _ => rfl⟩
    obtain ⟨i, hi⟩ : ∃ i : ℕ → ℤ, ∀ n, i n = round (c * t n - B) := ⟨_, fun _ => rfl⟩
    have e0 : Tendsto (fun n => (j n : ℝ) + b / a * m n - A) atTop (𝓝 0) := by
      have := l0.sub (l2.const_mul (b / a))
      rw [mul_zero, sub_zero] at this
      exact this.congr fun n => by rw [hj, hm]; push_cast; ring
    have e1 : Tendsto (fun n => c * m n - B - i n) atTop (𝓝 0) := by
      have := l1.sub (l2.const_mul c)
      rw [mul_zero, sub_zero] at this
      exact this.congr fun n => by rw [hi, hm]; ring
    refine mem_closure_of_tendsto (b := atTop) (f := fun n => Complex.exp ((j n : ℂ) * (a + Complex.I * x) + (m n : ℂ) * (b + Complex.I * y))) ?_ (Eventually.of_forall fun n => ⟨(j n, m n), rfl⟩)
    have e2 : Tendsto (fun n => u + (((a * ((j n : ℝ) + b / a * m n - A) : ℝ) : ℂ) + Complex.I * ((x * ((j n : ℝ) + b / a * m n - A) + 2 * Real.pi * (c * m n - B - i n) : ℝ) : ℂ))) atTop (𝓝 u) := by
      have g1 : Tendsto (fun n => a * ((j n : ℝ) + b / a * m n - A)) atTop (𝓝 0) := by simpa using e0.const_mul a
      have g2 : Tendsto (fun n => x * ((j n : ℝ) + b / a * m n - A) + 2 * Real.pi * (c * m n - B - i n)) atTop (𝓝 0) := by simpa using (e0.const_mul x).add (e1.const_mul (2 * Real.pi))
      have g1' := (Complex.continuous_ofReal.tendsto 0).comp g1
      have g2' := ((Complex.continuous_ofReal.tendsto 0).comp g2).const_mul Complex.I
      have := (g1'.add g2').const_add u
      simpa using this
    refine ((Complex.continuous_exp.tendsto u).comp e2).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← Complex.exp_periodic.int_mul (i n)]
    congr 1
    have hu : u = ((a * A : ℝ) : ℂ) + Complex.I * ((x * A + 2 * Real.pi * B : ℝ) : ℂ) := by
      have h1 : a * A = u.re := by rw [hA]; field_simp
      have h2 : x * A + 2 * Real.pi * B = u.im := by rw [hB]; field_simp; ring
      rw [h1, h2, mul_comm]; exact (Complex.re_add_im u).symm
    have hc' : 2 * Real.pi * c = y - b / a * x := by rw [hc]; field_simp
    have r1 : a * ((j n : ℝ) + b / a * m n - A) = j n * a + m n * b - a * A := by field_simp
    have r2 : x * ((j n : ℝ) + b / a * m n - A) + 2 * Real.pi * (c * m n - B - i n) = j n * x + m n * y - (x * A + 2 * Real.pi * B) - i n * (2 * Real.pi) := by linear_combination (m n : ℝ) * hc'
    rw [r1, r2, hu]
    push_cast; ring
  have h0 : (univ : Set ℂ) ⊆ closure (range fun k : ℤ × ℤ => Complex.exp (k.1 * (a + Complex.I * x) + k.2 * (b + Complex.I * y))) := by
    rw [← (dense_compl_singleton (0 : ℂ)).closure_eq]
    exact closure_minimal key isClosed_closure
  exact fun v => h0 (mem_univ v)

/-- **Two primes carry one star near every point of the sky.** -/
theorem two_fill_the_sky (hL : OAILogIndependence.{0}) {p : Fin 2 → ℕ} {θ : Fin 2 → ℝ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (ha : ∀ i, Complex.exp ((θ i : ℂ) * Complex.I) ∈ algebraicClosure ℚ ℂ)
    (hθ : LinearIndependent ℚ fun o : Option (Fin 2) => Option.elim o Real.pi θ) {w : ℂ} (hw : w ≠ 0) :
    DenseRange fun k : ℤ × ℤ => sky (boost (k.1 * step (p 0) (θ 0) + k.2 * step (p 1) (θ 1))) w := by
  have hexp : ∀ j, Complex.exp (logs p θ j) ∈ algebraicClosure ℚ ℂ := by
    rintro (i | _ | i)
    · rw [mem_algebraicClosure_iff]
      have h0 : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
      show IsAlgebraic ℚ (Complex.exp ((Real.log (p i) : ℝ) : ℂ))
      rw [← Complex.ofReal_exp, Real.exp_log h0]
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (p i : ℚ)
    · rw [mem_algebraicClosure_iff]
      show IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * Complex.I))
      rw [Complex.exp_pi_mul_I]
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)
    · exact ha i
  have hA := hL _ (logs p θ) hexp (logs_independent hp hinj hθ)
  have hlog : ∀ i, Real.log (p i) ≠ 0 := fun i => (Real.log_pos (by exact_mod_cast (hp i).one_lt)).ne'
  have hf : Free ![Real.log (p 1) / Real.log (p 0), (2 * θ 1 - Real.log (p 1) / Real.log (p 0) * (2 * θ 0)) / (2 * Real.pi), 1] := fun k hk => by
    have hreal : (k 0 : ℝ) * (Real.pi * Real.log (p 1)) + k 1 * (θ 1 * Real.log (p 0) - Real.log (p 1) * θ 0) + k 2 * (Real.pi * Real.log (p 0)) = 0 := by
      rw [Fin.sum_univ_three] at hk
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hk
      have h1 := hlog 0
      have h2 := Real.pi_ne_zero
      have h3 : (Real.pi * Real.log (p 0)) * ((k 0 : ℝ) * (Real.log (p 1) / Real.log (p 0)) + k 1 * ((2 * θ 1 - Real.log (p 1) / Real.log (p 0) * (2 * θ 0)) / (2 * Real.pi)) + k 2) = 0 := by rw [hk, mul_zero]
      rw [← h3]; field_simp
    let P : MvPolynomial (Fin 2 ⊕ Option (Fin 2)) (algebraicClosure ℚ ℂ) :=
      (k 0 : MvPolynomial (Fin 2 ⊕ Option (Fin 2)) (algebraicClosure ℚ ℂ)) * (MvPolynomial.X (Sum.inr none) * MvPolynomial.X (Sum.inl 1)) +
        (k 1 : MvPolynomial (Fin 2 ⊕ Option (Fin 2)) (algebraicClosure ℚ ℂ)) * (MvPolynomial.X (Sum.inr (some 1)) * MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr (some 0))) +
        (k 2 : MvPolynomial (Fin 2 ⊕ Option (Fin 2)) (algebraicClosure ℚ ℂ)) * (MvPolynomial.X (Sum.inr none) * MvPolynomial.X (Sum.inl 0))
    have hev : ∀ v : Fin 2 ⊕ Option (Fin 2) → ℂ, MvPolynomial.aeval v P = (k 0 : ℂ) * (v (Sum.inr none) * v (Sum.inl 1)) + k 1 * (v (Sum.inr (some 1)) * v (Sum.inl 0) - v (Sum.inl 1) * v (Sum.inr (some 0))) + k 2 * (v (Sum.inr none) * v (Sum.inl 0)) := fun v => by
      simp only [P, map_mul, map_add, map_sub, map_intCast, MvPolynomial.aeval_X]
    have hP : P = 0 := by
      refine (injective_iff_map_eq_zero _).1 hA P ?_
      rw [hev]
      have h1 := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hreal
      simp only [Complex.ofReal_zero, zero_mul] at h1
      rw [← h1]
      simp only [logs, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
      push_cast; ring
    have v := fun f g => hev (Sum.elim f g)
    simp only [hP, map_zero, Sum.elim_inl, Sum.elim_inr] at v
    have a0 := v ![0, 1] fun o => Option.elim o 1 fun _ => 0
    have a1 := v ![1, 0] fun o => Option.elim o 0 ![0, 1]
    have a2 := v ![1, 0] fun o => Option.elim o 1 fun _ => 0
    simp at a0 a1 a2
    funext i
    fin_cases i
    exacts [by exact_mod_cast a0.symm, by exact_mod_cast a1.symm, by exact_mod_cast a2.symm]
  have h := two_steps_fill (hlog 0) hf
  have hm : DenseRange fun z : ℂ => z * w := (mul_right_surjective₀ hw).denseRange
  have e : (fun k : ℤ × ℤ => sky (boost (k.1 * step (p 0) (θ 0) + k.2 * step (p 1) (θ 1))) w) = (fun z : ℂ => z * w) ∘ fun k : ℤ × ℤ => Complex.exp (k.1 * (Real.log (p 0) + Complex.I * (2 * θ 0 : ℝ)) + k.2 * (Real.log (p 1) + Complex.I * (2 * θ 1 : ℝ))) :=
    funext fun k => by simp only [Function.comp_apply, boost_sky, step]
  rw [e]
  exact hm.comp h (by fun_prop)

/-- **Ramanujan's `Δ` at any two primes below 20 carries one star near every point of the sky of four-dimensional space-time.** -/
theorem delta_fills_the_sky (hL : OAILogIndependence.{0}) {i j : Fin 8} (hij : i ≠ j) {w : ℂ} (hw : w ≠ 0) :
    DenseRange fun k : ℤ × ℤ => sky (boost (k.1 * step (primesLtTwenty i) (deltaAngle (primesLtTwenty i)) + k.2 * step (primesLtTwenty j) (deltaAngle (primesLtTwenty j)))) w := by
  have hinj : Function.Injective ![i, j] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  have h := two_fill_the_sky hL (p := fun x => primesLtTwenty (![i, j] x)) (θ := fun x => deltaAngle (primesLtTwenty (![i, j] x))) (fun x => primesLtTwenty_prime _) (primesLtTwenty_injective.comp hinj)
    (fun x => (heckeAngle_spec (pow_pos (primesLtTwenty_prime _).pos 11) (by
      rw [tau_primesLtTwenty]
      generalize ![i, j] x = y
      fin_cases y <;> norm_num [primesLtTwenty])).2)
    (by
      have h1 := deltaAngles_lt_twenty_linearIndependent.comp (Option.map ![i, j]) (Option.map_injective hinj)
      have e : (fun o : Option (Fin 2) => Option.elim o Real.pi fun x => deltaAngle (primesLtTwenty (![i, j] x))) = (fun o : Option (Fin 8) => Option.elim o Real.pi fun j => deltaAngle (primesLtTwenty j)) ∘ Option.map ![i, j] := by
        funext o; rcases o with _ | x <;> rfl
      rw [e]; exact h1) hw
  exact h

end RH.LightVortex

end

#print axioms RH.LightVortex.curve_moves
#print axioms RH.LightVortex.carry_mul
#print axioms RH.LightVortex.carry_injective
#print axioms RH.LightVortex.star_euler
#print axioms RH.LightVortex.one_turn
#print axioms RH.LightVortex.two_steps_fill
#print axioms RH.LightVortex.two_fill_the_sky
#print axioms RH.LightVortex.delta_fills_the_sky
