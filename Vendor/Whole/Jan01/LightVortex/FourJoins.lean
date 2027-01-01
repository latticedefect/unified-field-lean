import Vendor.Whole.Jan01.LightVortex.Leaf
import Vendor.Whole.Nov18.H4Fold.H4FoldClock
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Vacuum
import Vendor.Whole.Jan01.FrontPage.Two

/-!
# The joins of the four dimensions: every prime's return is the horizon of a Kerr hole, its scale is a lattice step and a wave its turn, and the golden fold of `E₈` is a leaf too

Tom, 2027-01-01: "look more to wired in please", "and do the joins". `FourSpace.lean` and `Leaf.lean` used the tree; here the tree's own objects are joined to them.

**1. Holes of four dimensions.** `RH.LightVortex.prime_hole` had the scale of a prime as a whole turn of a Kerr hole, and lost the turn of Frobenius; `prime_spacetime` had both, in more dimensions.
* **`return_is_kerr`**: every return, of scale `P > 0` and turn `x > 0`, is what the horizon of a Kerr hole, empty space of four dimensions, does to space-time in the time `P/κ`: `boost ((κ + iΩ) P/κ) = boost (P + ix)`. **`kerr_shape`**: and its shape is fixed, `(a/M)² = x²/(P² + x²)`.
* **`curve_kerr`**: so for an elliptic curve over `𝔽_p` there is a Kerr hole whose horizon moves space-time, in the time `log p/κ`, by the spin matrix `diag(α, α⁻¹)` of Frobenius. No hypothesis.
* **`no_shared_hole`**, **`delta_holes_differ`**: two primes do not have a hole of one shape, if the logarithms and angles have no relation; for `Δ` at any two primes below 20 on `OAILogIndependence`.
* **`leaf_kerr`**: the step of `E₈ ⊕ U` on its leaf is the horizon of a Kerr hole too, in the time `log λ/κ`.

**2. The scale is a lattice step and the vacuum, the turn is a wave.**
* **`return_splits`**: the return is a boost and a turn, and `√p` times their traces are `p + 1`, the vacuum's Hecke value, and `a_p`, the wave's (`RH.PenroseSky.vacuum_sky`, `ramanujan_iff_sky_turns`).
* **`neighbour_scale`**: the boost is that of Kneser's step at `p` on `E₈ ⊕ U` (`RH.D16Rung.boostU`).
* **`scale_is_energy`**: the scale of the motion of `n` is the energy of the level `n` in the world of the primes (`RH.FrontPage.primes`).

**3. The golden fold.** The tree's first shadow: `E₈` onto four dimensions by the clock `C`, `C² = C + 1` (`RH.Connect.H4Fold.clock`).
* **`golden_dim`**: the directions that the clock makes `φ` times longer are four. **`golden_irrational`**: no whole-number combination of the eight coordinates vanishes on them. **`golden_ray`**: one ray in them fills the torus of `E₈`, and the clock acts on it as a zoom of its time by `φ`: `RH.HoleQuasicrystal.golden_every_scale` on eight rates in place of two. **`golden_ray_hole`**: and it is the horizon of a vacuum hole.
* **`lehmer_zoom`**: the same for the ray of light of `Leaf.lean`, with Lehmer's number for `φ`.
* `exists_free`: a leaf on which no whole-number combination vanishes has a ray that fills.

**What it teaches.** The primes need no extra dimensions: each is a hole in our four. What the tree called the hole of a prime by its scale alone now has Frobenius in it. And the two leaves, the golden of `E₈` and Lehmer's of `E₈ ⊕ U`, are of one kind.

**Triviality check.** A Kerr hole has one free ratio, `Ω/κ`, and a return has one, `x/P`; the content is that both are the data of the same Lorentz map. It does not say that the hole knows the prime: the time `log p/κ` is put in. `golden_irrational` is that `ψ` is irrational.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set Matrix RH.PenroseSky RH.PhaseIndependence RH.HoleComplexTime RH.KerrComplexTime
open RH.GravityLaw (IsVacuum)

/-! ## 1. Holes of four dimensions -/

/-- **The shape of the hole of a return**: `Ω/κ = x/P` exactly for `(a/M)² = x²/(P² + x²)`. -/
theorem kerr_shape {M a P x : ℝ} (ha : 0 < a) (h : a < M) (hP : 0 < P) (hx : 0 < x) : omp M a / kp M a = x / P ↔ (a / M) ^ 2 = x ^ 2 / (P ^ 2 + x ^ 2) := by
  have hM : 0 < M := ha.trans h
  have hd : 0 < M ^ 2 - a ^ 2 := by nlinarith
  have hs := Real.sqrt_pos.2 hd
  have e1 : a / √(M ^ 2 - a ^ 2) = x / P ↔ (a / √(M ^ 2 - a ^ 2)) ^ 2 = (x / P) ^ 2 := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).symm
  rw [(kerr_ratio h ha).1, e1, div_pow, div_pow, div_pow, Real.sq_sqrt hd.le, div_eq_div_iff hd.ne' (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h1 <;> linarith

/-- **Every return is the horizon of a Kerr hole.** For a scale `P` and a turn `x`, both positive, there is an exact solution of Einstein's vacuum equations in four dimensions whose horizon, turning at `Ω` and boosting at `κ`, moves space-time in the time `P/κ` by the boost `P` and the turn `x`. -/
theorem return_is_kerr {P x : ℝ} (hP : 0 < P) (hx : 0 < x) : ∃ M a : ℝ, 0 < a ∧ a < M ∧ IsVacuum (RH.GravityLaw.KerrVacuum.kerrCos M a) (RH.GravityLaw.KerrVacuum.ansatzDomain a (RH.GravityLaw.KerrVacuum.kerrH M)) ∧ 0 < kp M a ∧
    (a / M) ^ 2 = x ^ 2 / (P ^ 2 + x ^ 2) ∧ boost ((kp M a + Complex.I * omp M a) * (P / kp M a : ℝ)) = boost (P + Complex.I * x) := by
  obtain ⟨M, a, ha, h, hr⟩ := every_point (div_pos hx hP)
  have hk : 0 < kp M a := by
    have h1 := RH.PenroseFigures.omp_pos'' M ha
    by_contra hn
    have h2 : omp M a / kp M a ≤ 0 := div_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 hn)
    rw [hr] at h2
    exact absurd (div_pos hx hP) (not_lt.2 h2)
  refine ⟨M, a, ha, h, RH.GravityLaw.KerrVacuum.kerr_isVacuum M a, hk, (kerr_shape ha h hP hx).1 hr, ?_⟩
  congr 1
  have e : omp M a * (P / kp M a) = x := by
    rw [div_eq_iff hk.ne'] at hr
    rw [hr]; field_simp
  have e' : kp M a * (P / kp M a) = P := by field_simp
  calc ((kp M a : ℂ) + Complex.I * omp M a) * ((P / kp M a : ℝ) : ℂ) = ((kp M a * (P / kp M a) : ℝ) : ℂ) + Complex.I * ((omp M a * (P / kp M a) : ℝ) : ℂ) := by push_cast; ring
    _ = _ := by rw [e, e']

/-- **At every prime Frobenius is the horizon of a hole.** For an elliptic curve over `𝔽_p` there are an eigenvalue `α` of Frobenius and a Kerr hole, empty space of four dimensions, whose horizon moves space-time in the time `log p/κ` by the spin matrix `diag(α, α⁻¹)`. -/
theorem curve_kerr {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (hk : Nat.card k = p) (W : WeierstrassCurve k) [W.IsElliptic] :
    ∃ (α : ℂ) (M a : ℝ), α + (starRingEnd ℂ) α = W.traceOfFrobenius ∧ α * (starRingEnd ℂ) α = p ∧ 0 < a ∧ a < M ∧
      IsVacuum (RH.GravityLaw.KerrVacuum.kerrCos M a) (RH.GravityLaw.KerrVacuum.ansatzDomain a (RH.GravityLaw.KerrVacuum.kerrH M)) ∧
      boost ((kp M a + Complex.I * omp M a) * (Real.log p / kp M a : ℝ)) = !![α, 0; 0, α⁻¹] := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hs2 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = W.traceOfFrobenius := ⟨_, rfl⟩
  have hb : (t : ℝ) ^ 2 ≤ 4 * p := by
    have := RH.FreyStitch.hasse_bound W
    rw [hk, ← ht] at this
    exact_mod_cast this
  have hl : |(t : ℝ) / (2 * √(p : ℝ))| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * √(p : ℝ)), div_le_one (by positivity)]
    exact abs_le_of_sq_le_sq (by rw [mul_pow, hs2]; linarith) (by positivity)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.arccos ((t : ℝ) / (2 * √(p : ℝ))) := ⟨_, rfl⟩
  have hc : 2 * √(p : ℝ) * Real.cos θ = t := by
    rw [hθ, Real.cos_arccos (abs_le.1 hl).1 (abs_le.1 hl).2]; field_simp
  have h0 : 0 < θ := by
    refine lt_of_le_of_ne (by rw [hθ]; exact Real.arccos_nonneg _) fun h => ?_
    rw [← h, Real.cos_zero, mul_one] at hc
    exact hp.out.irrational_sqrt ⟨(t : ℚ) / 2, by push_cast; linarith⟩
  obtain ⟨M, a, ha, h, hv, -, -, hm⟩ := return_is_kerr (Real.log_pos (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)) (mul_pos two_pos h0)
  have hconj : (starRingEnd ℂ) ((√(p : ℝ) : ℝ) * Complex.exp (θ * Complex.I)) = (√(p : ℝ) : ℝ) * Complex.exp (-(θ * Complex.I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  refine ⟨(√(p : ℝ) : ℝ) * Complex.exp (θ * Complex.I), M, a, ?_, ?_, ha, h, hv, ?_⟩
  · rw [hconj, ← ht]
    have h1 : ((2 * √(p : ℝ) * Real.cos θ : ℝ) : ℂ) = (t : ℂ) := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hc
    rw [← h1]; push_cast; rw [Complex.cos]; ring_nf
  · rw [hconj, mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le, Complex.ofReal_natCast]
  · rw [hm, ← boost_step hp.out.pos]; rfl

/-- **Two primes have no hole of one shape**, if their logarithms and angles have no relation. -/
theorem no_shared_hole (hL : OAILogIndependence.{0}) {ι : Type} [Fintype ι] {p : ι → ℕ} {θ : ι → ℝ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (ha : ∀ i, Complex.exp ((θ i : ℂ) * Complex.I) ∈ algebraicClosure ℚ ℂ)
    (hθ : LinearIndependent ℚ fun o : Option ι => Option.elim o Real.pi θ) {i j : ι} (hij : i ≠ j) {M a : ℝ} : ¬(omp M a / kp M a = 2 * θ i / Real.log (p i) ∧ omp M a / kp M a = 2 * θ j / Real.log (p j)) := by
  classical
  rintro ⟨h1, h2⟩
  have hf := rates_free hL hp hinj ha hθ
  have h3 : θ i / Real.log (p i) = θ j / Real.log (p j) := by
    have := h1.symm.trans h2
    rw [mul_div_assoc, mul_div_assoc] at this
    exact mul_left_cancel₀ two_ne_zero this
  have h4 := hf (Pi.single (Sum.inr i) 1 - Pi.single (Sum.inr j) 1) (by
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    simp only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, rates, Sum.elim_inr]
    rw [mul_comm Real.pi, mul_comm Real.pi, ← div_div, ← div_div, h3, sub_self])
  have h5 := congrFun h4 (Sum.inr i)
  simp [Pi.single_apply, hij] at h5

/-- **Ramanujan's `Δ` has a hole of another shape at each of the primes below 20.** -/
theorem delta_holes_differ (hL : OAILogIndependence.{0}) {i j : Fin 8} (hij : i ≠ j) {M a : ℝ} :
    ¬(omp M a / kp M a = 2 * deltaAngle (primesLtTwenty i) / Real.log (primesLtTwenty i) ∧ omp M a / kp M a = 2 * deltaAngle (primesLtTwenty j) / Real.log (primesLtTwenty j)) :=
  no_shared_hole hL primesLtTwenty_prime primesLtTwenty_injective (fun j => (heckeAngle_spec (pow_pos (primesLtTwenty_prime j).pos 11) (by
    rw [tau_primesLtTwenty]
    fin_cases j <;> norm_num [primesLtTwenty])).2) deltaAngles_lt_twenty_linearIndependent hij

open RH.LehmerMahler in
/-- **The step of `E₈ ⊕ U` on its leaf is the horizon of a Kerr hole.** With the leaf `E` of `leaf`: what the hole's horizon does to an event in the time `log λ/κ`, the lattice's step does to its place in the ten dimensions. -/
theorem leaf_kerr {y : ℝ} (hT : T y = 0) (hy : y ^ 2 < 4) : ∃ (u w p q : Fin 10 → ℝ) (M a : ℝ), 0 < a ∧ a < M ∧ IsVacuum (RH.GravityLaw.KerrVacuum.kerrCos M a) (RH.GravityLaw.KerrVacuum.ansatzDomain a (RH.GravityLaw.KerrVacuum.kerrH M)) ∧
    (∀ X, pr (wind u w p q X) (wind u w p q X) = -(X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2)) ∧
    ∀ X : Fin 4 → ℝ, ∃ Y : Fin 4 → ℝ, move (boost ((kp M a + Complex.I * omp M a) * (Real.log lehmerNumber / kp M a : ℝ))) (event (X 0) (X 1) (X 2) (X 3)) = event (Y 0) (Y 1) (Y 2) (Y 3) ∧ stepM ℝ *ᵥ wind u w p q X = wind u w p q Y := by
  obtain ⟨x, u, w, p, q, -, hf, hs, -, -⟩ := leaf hT hy
  -- a positive angle with the same turn
  obtain ⟨n, hn⟩ := exists_nat_gt (-x / (2 * Real.pi))
  have hx : 0 < x + n * (2 * Real.pi) := by
    rw [div_lt_iff₀ Real.two_pi_pos] at hn; linarith
  have hl : ∀ η X, lor η (x + n * (2 * Real.pi)) X = lor η x X := fun η X => by simp only [lor, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  obtain ⟨M, a, ha, h, hv, -, -, hm⟩ := return_is_kerr (Real.log_pos one_lt_lehmerNumber) hx
  exact ⟨u, w, p, q, M, a, ha, h, hv, hf, fun X => ⟨_, by rw [hm]; exact lor_is_boost _ _ X, by rw [hs, hl]⟩⟩

/-! ## 2. The scale and the turn apart -/

/-- **The return of a prime is the vacuum's boost and the wave's turn.** `√p` times the trace of the first is `p + 1`, and of the second `2√p cos θ`, the Hecke values of the vacuum and of the wave. -/
theorem return_splits {p : ℕ} (hp : 0 < p) (θ : ℝ) : boost (step p θ) = boost (Real.log p : ℝ) * boost (Complex.I * (2 * θ : ℝ)) ∧
    ((√(p : ℝ) : ℝ) : ℂ) * (boost (Real.log p : ℝ)).trace = ((p + 1 : ℝ) : ℂ) ∧ ((√(p : ℝ) : ℝ) : ℂ) * (boost (Complex.I * (2 * θ : ℝ))).trace = ((2 * √(p : ℝ) * Real.cos θ : ℝ) : ℂ) := by
  refine ⟨by rw [boost_mul, step], (vacuum_sky (by exact_mod_cast hp)).symm, ?_⟩
  have e : Complex.I * ((2 * θ : ℝ) : ℂ) / 2 = (θ : ℂ) * Complex.I := by push_cast; ring
  rw [boost_trace, e, Complex.cosh_mul_I]
  push_cast; ring

/-- **The scale of a prime is the boost of Kneser's step at `p`** on the plane of `E₈ ⊕ U`: it divides one direction of light by `p` and multiplies the other. -/
theorem neighbour_scale {p : ℕ} (hp : 0 < p) (v : Fin 8 → ℚ) (a b : ℚ) :
    move (boost (Real.log p : ℝ)) (event ((b + a) / 2) 0 0 ((b - a) / 2)) =
      event (((RH.D16Rung.boostU (p : ℚ) (v, a, b)).2.2 + (RH.D16Rung.boostU (p : ℚ) (v, a, b)).2.1) / 2) 0 0 (((RH.D16Rung.boostU (p : ℚ) (v, a, b)).2.2 - (RH.D16Rung.boostU (p : ℚ) (v, a, b)).2.1) / 2) := by
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h := boost_event (Real.log p) 0 ((b + a) / 2) 0 0 ((b - a) / 2)
  rw [Complex.ofReal_zero, mul_zero, add_zero] at h
  rw [h, RH.D16Rung.boostU_apply, Real.cosh_log h0, Real.sinh_log h0]
  congr 1
  · push_cast; field_simp; ring
  · ring
  · ring
  · push_cast; field_simp; ring

/-- **The scale of the motion is the energy in the world of the primes**: the level `n` of `RH.FrontPage.primes`, the world whose sum is `ζ`, is the whole number `n + 1`, and its energy is the scale by which that number moves space-time. -/
theorem scale_is_energy (θ : ℕ → ℝ) (n : ℕ) : (total θ (n + 1)).re = RH.FrontPage.primes.energy n := by
  rw [carry_scale θ n.succ_ne_zero]
  show Real.log ((n + 1 : ℕ) : ℝ) = Real.log ((n : ℝ) + 1)
  push_cast; rfl

/-! ## 3. The golden fold -/

/-- **A leaf on which no whole-number combination vanishes has a ray that fills.** -/
theorem exists_free {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (h : ∀ k : Fin n → ℤ, (∀ v ∈ W, ∑ i, (k i : ℝ) * v i = 0) → k = 0) : ∃ v ∈ W, Free v := by
  let b := Module.finBasis ℝ W
  let P : (Fin n → ℤ) → Polynomial ℝ := fun k => ∑ j, Polynomial.C (∑ i, (k i : ℝ) * (b j : Fin n → ℝ) i) * Polynomial.X ^ (j : ℕ)
  have hP : ∀ k, P k = 0 → k = 0 := fun k hk => h k fun v hv => by
    have hj : ∀ j, ∑ i, (k i : ℝ) * (b j : Fin n → ℝ) i = 0 := fun j => by
      have h1 := congrArg (fun q : Polynomial ℝ => q.coeff j) hk
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h1
      rw [Finset.sum_eq_single j] at h1
      · simpa using h1
      · intro i _ hij; rw [if_neg (fun e => hij (Fin.ext e.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hv' : v = ∑ j, b.repr ⟨v, hv⟩ j • (b j : Fin n → ℝ) := by
      have := congrArg W.subtype (b.sum_repr ⟨v, hv⟩)
      rw [map_sum] at this
      simp only [map_smul, Submodule.subtype_apply] at this
      exact this.symm
    rw [hv']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i, (k i : ℝ) * (b.repr ⟨v, hv⟩ j * (b j : Fin n → ℝ) i) = b.repr ⟨v, hv⟩ j * ∑ i, (k i : ℝ) * (b j : Fin n → ℝ) i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hj, mul_zero]
  have hc : (⋃ k : Fin n → ℤ, {t : ℝ | P k ≠ 0 ∧ (P k).eval t = 0}).Countable := countable_iUnion fun k => by
    by_cases hk : P k = 0
    · simp [hk]
    · exact ((P k).roots.toFinset.finite_toSet.subset fun t ht => by simpa [hk] using ht.2).countable
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ ⋃ k : Fin n → ℤ, {t : ℝ | P k ≠ 0 ∧ (P k).eval t = 0} := by
    by_contra hn
    push Not at hn
    exact not_countable_univ (hc.mono fun t _ => hn t)
  refine ⟨∑ j : Fin (Module.finrank ℝ W), t ^ (j : ℕ) • (b j : Fin n → ℝ), Submodule.sum_mem _ fun j _ => W.smul_mem _ (b j).2, fun k hk => hP k ?_⟩
  by_contra h0
  refine ht (mem_iUnion.2 ⟨k, h0, ?_⟩)
  rw [← hk]
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

open RH.Connect.H4Fold Real

/-- The clock of `E₈` on real coordinates. -/
def clockR : Matrix (Fin 8) (Fin 8) ℝ := clock.map (Int.cast : ℤ → ℝ)

theorem clockR_sq : clockR * clockR = clockR + 1 := by
  have h := congrArg (fun A : Matrix (Fin 8) (Fin 8) ℤ => A.map (Int.cast : ℤ → ℝ)) clock_spec.2.2.1
  ext i j
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul, Int.cast_add] at h1
  simp only [clockR, Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, h1]
  split_ifs <;> simp

/-- **The golden leaf**: the directions of `E₈` that the clock makes `φ` times longer. -/
def goldenLeaf : Submodule ℝ (Fin 8 → ℝ) := LinearMap.ker (Matrix.toLin' clockR - goldenRatio • LinearMap.id)

theorem mem_goldenLeaf (v : Fin 8 → ℝ) : v ∈ goldenLeaf ↔ clockR *ᵥ v = goldenRatio • v := by
  rw [goldenLeaf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Matrix.toLin'_apply]; rfl

theorem golden_image (v : Fin 8 → ℝ) : clockR *ᵥ v - goldenConj • v ∈ goldenLeaf := by
  rw [mem_goldenLeaf, mulVec_sub, mulVec_mulVec, clockR_sq, add_mulVec, one_mulVec, mulVec_smul]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(clockR *ᵥ v) i) * goldenRatio_add_goldenConj + v i * goldenRatio_mul_goldenConj

/-- **It is four-dimensional.** -/
theorem golden_dim : Module.finrank ℝ goldenLeaf = 4 := by
  have hne : goldenRatio - goldenConj ≠ 0 := by rw [goldenRatio_sub_goldenConj]; positivity
  let f : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) := (goldenRatio - goldenConj)⁻¹ • (Matrix.toLin' clockR - goldenConj • LinearMap.id)
  have hf : ∀ v, f v = (goldenRatio - goldenConj)⁻¹ • (clockR *ᵥ v - goldenConj • v) := fun v => rfl
  have hproj : LinearMap.IsProj goldenLeaf f := ⟨fun v => by rw [hf]; exact goldenLeaf.smul_mem _ (golden_image v), fun v hv => by
    rw [hf, (mem_goldenLeaf v).1 hv, ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]⟩
  have h := hproj.trace
  have ht : (clockR).trace = 4 := by
    have : clock.trace = 4 := by decide
    have h1 := congrArg (Int.cast : ℤ → ℝ) this
    simpa [clockR, Matrix.trace] using h1
  simp only [f, map_smul, map_sub, Matrix.trace_toLin'_eq, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul, ht] at h
  have h2 : (Module.finrank ℝ goldenLeaf : ℝ) = 4 := by
    rw [← h, inv_mul_eq_iff_eq_mul₀ hne]
    have := goldenRatio_add_goldenConj
    push_cast; linarith
  exact_mod_cast h2

/-- **No whole-number combination of the eight coordinates vanishes on the golden leaf.** -/
theorem golden_irrational (k : Fin 8 → ℤ) (h : ∀ v ∈ goldenLeaf, ∑ i, (k i : ℝ) * v i = 0) : k = 0 := by
  funext j
  have h1 := h _ (golden_image (Pi.single j 1))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = ∑ i, (k i : ℝ) * (clockR *ᵥ Pi.single j 1) i := ⟨∑ i, k i * RH.Connect.H4Fold.clock i j, by simp [clockR]⟩
  have h2 : (m : ℝ) - goldenConj * k j = 0 := by
    rw [hm, ← h1]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]; ring
    · intro i _ hi; rw [Pi.single_eq_of_ne hi]; ring
    · intro h; exact absurd (Finset.mem_univ j) h
  by_contra h0
  have h3 : (k j : ℝ) ≠ 0 := by exact_mod_cast h0
  refine goldenConj_irrational ⟨(m : ℚ) / k j, ?_⟩
  push_cast
  rw [div_eq_iff h3]; linarith

/-- An integer matrix on the torus. -/
def act {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : UnitAddTorus (Fin n)) : UnitAddTorus (Fin n) := fun i => ∑ j, A i j • x j

/-- **On a ray that it stretches, an integer matrix is a zoom of time.** -/
theorem act_line {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {v : Fin n → ℝ} {c : ℝ} (h : A.map (Int.cast : ℤ → ℝ) *ᵥ v = c • v) (t : ℝ) : act A (line v t) = line v (c * t) := by
  funext i
  have h1 := congrFun h i
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1
  simp only [act, line]
  have e : ∀ j, A i j • ((v j * t : ℝ) : UnitAddCircle) = (((A i j : ℝ) * v j * t : ℝ) : UnitAddCircle) := fun j => by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; congr 1; ring
  simp only [e]
  have e2 : ((∑ j, (A i j : ℝ) * v j * t : ℝ) : UnitAddCircle) = ∑ j, (((A i j : ℝ) * v j * t : ℝ) : UnitAddCircle) := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (fun j => (A i j : ℝ) * v j * t) Finset.univ
  rw [← e2, ← Finset.sum_mul, h1]
  congr 1; ring

/-- **One ray of the golden leaf fills the torus of `E₈`**, at late times, and the clock acts on it as a zoom of its time by `φ`. -/
theorem golden_ray : ∃ v ∈ goldenLeaf, Free v ∧ (∀ z : E8Torus, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n => line v (s n)) atTop (𝓝 z)) ∧ ∀ t : ℝ, clockTorus (line v t) = line v (goldenRatio * t) := by
  obtain ⟨v, hv, hf⟩ := exists_free goldenLeaf golden_irrational
  exact ⟨v, hv, hf, late_sequence hf, fun t => act_line clock ((mem_goldenLeaf v).1 hv) t⟩

open RH.GravityLaw.MyersPerryVacuum RH.HoleQuasicrystal in
/-- **And it is the horizon of a vacuum hole.** -/
theorem golden_ray_hole : ∃ v ∈ goldenLeaf, ∃ (μ κ : ℝ) (a : Fin 8 → ℝ), 0 < μ ∧ 0 < κ ∧ (∀ c, IsVacuum (mpMetric μ a c) (mpDomain μ a c)) ∧ horizonFn μ a 1 = 0 ∧ (∀ r, 1 < r → 0 < horizonFn μ a r) ∧ (mpOm a 1 = fun i => κ * v i) ∧
    ∀ z, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun k => spiral (mpOm a 1) (s k)) atTop (𝓝 z) := by
  obtain ⟨v, hv, hf, -, -⟩ := golden_ray
  obtain ⟨μ, κ, a, hμ, hκ, h1, h2, h3⟩ := every_spiral_occurs (by norm_num : 0 < 8) v
  exact ⟨v, hv, μ, κ, a, hμ, hκ, fun c => mpMetric_isVacuum μ a c, h1, h2, h3, spiral_fills (by rw [h3]; exact hf.scale hκ.ne')⟩

open RH.LehmerMahler RH.PlaneJoins in
/-- **The ray of light of Lehmer's leaf**: null for `E₈ ⊕ U`, it fills the torus of ten, and the step of the lattice is a zoom of its time by Lehmer's number. -/
theorem lehmer_zoom : ∃ v : Fin 10 → ℝ, pr v v = 0 ∧ Free v ∧ (∀ z : UnitAddTorus (Fin 10), ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n => line v (s n)) atTop (𝓝 z)) ∧ ∀ t : ℝ, act coxStar (line v t) = line v (lehmerNumber * t) := by
  have hr : lehmerNumber ^ 10 + lehmerNumber ^ 9 - lehmerNumber ^ 7 - lehmerNumber ^ 6 - lehmerNumber ^ 5 - lehmerNumber ^ 4 - lehmerNumber ^ 3 + lehmerNumber + 1 = 0 := by exact_mod_cast over_lehmer over_lam y0_spec.2
  obtain ⟨v, hv, he⟩ := eigen_exists (K := ℝ) hr
  have hf := real_free over_lam y0_spec.2 hv he
  exact ⟨v, pr_eigen he he (by nlinarith [one_lt_lehmerNumber]), hf, late_sequence hf, fun t => act_line coxStar he t⟩

end RH.LightVortex

end

#print axioms RH.LightVortex.kerr_shape
#print axioms RH.LightVortex.return_is_kerr
#print axioms RH.LightVortex.curve_kerr
#print axioms RH.LightVortex.no_shared_hole
#print axioms RH.LightVortex.delta_holes_differ
#print axioms RH.LightVortex.leaf_kerr
#print axioms RH.LightVortex.return_splits
#print axioms RH.LightVortex.neighbour_scale
#print axioms RH.LightVortex.scale_is_energy
#print axioms RH.LightVortex.exists_free
#print axioms RH.LightVortex.golden_dim
#print axioms RH.LightVortex.golden_irrational
#print axioms RH.LightVortex.golden_ray
#print axioms RH.LightVortex.golden_ray_hole
#print axioms RH.LightVortex.lehmer_zoom
