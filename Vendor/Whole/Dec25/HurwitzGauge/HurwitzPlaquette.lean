import Vendor.Whole.Dec25.HurwitzGauge.ClassStep
import Vendor.Whole.Dec25.HurwitzWalk.OneHypothesis

/-!
# A gauge theory whose plaquette weight is the Hecke step of the Hurwitz quaternions

At an odd prime `p` the plaquette variable is `g (x/√p) g⁻¹`, `x` uniform among the `24 (p + 1)` Hurwitz quaternions of norm
`p` and `g` Haar on `SU(2)`. `hurwitzPoint p x = x/√p` is the tree's matrix `qmat x` (`EichlerHurwitz/HurwitzRep.lean`) over
`√p`, an element of `SU(2)`.

* `hurwitzKappa p n`: the coefficient at spin `n/2`, `hurwitzMean p χ_n / (n + 1)`; `coef_eq_hurwitzKappa`: it is the
  coefficient of the class step (`ClassStep.lean`), so the Wilson loops, the density and the torus there are Haar integrals of
  this theory. **`hurwitzKappa_forms`**: `κ_n = ∑_i a_i(p)/((p+1) √pⁿ (n+1))` over the newforms and oldforms of Eichler's link.
* With no hypothesis: `abs_hurwitzKappa_le_one`; `hurwitzKappa_eq_zero` (`n` odd, `2`, `4`, `10`); **`hurwitz_loop_odd`**: the
  loops of half-integer spin vanish at every area `≥ 1`; **`abs_hurwitzKappa_le_inv`**: `|κ_n| ≤ 2√p/(√3 (n+1))`;
  **`hurwitz_loop_gap`**: every loop with `n ≥ 1` is at most `((1 + √(1 - 3/(4p)))/2)^A`, an area law at every odd prime.
  The reason: no Hurwitz quaternion of prime norm is central, since `4p - (tr x)² ≥ 3`.
* Under `RamanujanAtTwo n p`: **`hurwitz_loop_ramanujan`** `|loop n A| ≤ (invDim n · 2√p/((p+1)(n+1)))^A ≤ (2√p/(p+1))^A`.
* **`hurwitz_torus`**: the torus of area `k ≥ 4` has partition function
  `∫∫ dens_k(a b a⁻¹ b⁻¹) = 1 + ∑_{n ≥ 1} (∑_i a_i(p)/((p+1) √pⁿ (n+1)))^k`: the Hecke eigenvalues of level 2 in a gauge
  theory's partition function, with no hypothesis.

**Triviality.** The coefficients are not Haar's (`κ_6 = 1/63`, `κ_8 = -13/243` at `p = 3`), and `κ_8 < 0`: the one-step weight is
not a positive-type weight, unlike Wilson's at every coupling. The fundamental loop is `0`, not merely small: this weight does
not see the centre, as for `SO(3)`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical Quaternion

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Finset CongruenceSubgroup UpperHalfPlane ModularFormClass
open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four RH.SpinCharacters RH.HurwitzWalk
open YMCentre.Compactified (halfReTr classAngle)
open RH.BoostRotation (su2Char)

/-! ## The points -/

/-- `x/√p` as a matrix. -/
def hurwitzMat (p : ℕ) (x : ℌ) : Matrix (Fin 2) (Fin 2) ℂ := (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • qmat (x : ℍ[ℚ])

theorem hurwitzMat_mem {p : ℕ} (hp : 0 < p) {x : ℌ} (hx : x ∈ S p) :
    hurwitzMat p x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hss : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ * (p : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀ (by exact_mod_cast hp.ne')]
  have hssC : ((((Real.sqrt p)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (p : ℂ) = 1 := by exact_mod_cast hss
  have hn : nrm x = p := mem_S.mp hx
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    have h1 : star (qmat (x : ℍ[ℚ])) * qmat (x : ℍ[ℚ]) = (p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.star_eq_conjTranspose, ← qmat_star, ← map_mul, ← hstar_val, ← Subring.coe_mul, hstar_mul_self, hn,
        Subring.coe_natCast, qmat_natCast]
    have h2 : star (hurwitzMat p x) = (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • star (qmat (x : ℍ[ℚ])) := by
      rw [hurwitzMat, star_smul, Complex.star_def, Complex.conj_ofReal]
    rw [h2, hurwitzMat, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, smul_smul, hssC, one_smul]
  · rw [hurwitzMat, Matrix.det_smul, det_qmat, Fintype.card_fin, ← nrm_cast, hn, pow_two]
    push_cast
    push_cast at hssC
    exact hssC

/-- **The point `x/√p ∈ SU(2)`** of a Hurwitz quaternion of norm `p` (`1` when the norm is not `p`). -/
def hurwitzPoint (p : ℕ) (x : ℌ) : SUN 2 :=
  if h : 0 < p ∧ x ∈ S p then ⟨hurwitzMat p x, hurwitzMat_mem h.1 h.2⟩ else 1

theorem halfReTr_hurwitzPoint {p : ℕ} (hp : 0 < p) {x : ℌ} (hx : x ∈ S p) :
    halfReTr (hurwitzPoint p x) = ((htr x : ℤ) : ℝ) / (2 * Real.sqrt p) := by
  have h1 : (qmat (x : ℍ[ℚ])).trace = (((htr x : ℤ) : ℝ) : ℂ) := by
    rw [trace_qmat, ← htr_cast]; push_cast; rfl
  rw [hurwitzPoint, dif_pos ⟨hp, hx⟩, halfReTr]
  show (Matrix.trace (hurwitzMat p x)).re / 2 = _
  rw [hurwitzMat, Matrix.trace_smul, h1, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem classAngle_hurwitzPoint {p : ℕ} (hp : 0 < p) {x : ℌ} (hx : x ∈ S p) :
    classAngle (hurwitzPoint p x) = hurwitzAngle p x := by
  rw [classAngle, halfReTr_hurwitzPoint hp hx, hurwitzAngle]

/-- **No Hurwitz quaternion of prime norm is central, with a margin**: `(tr x)² ≤ 4p - 3`. -/
theorem htr_sq_le_sub {p : ℕ} (hp : p.Prime) {x : ℌ} (hx : x ∈ S p) : (htr x) ^ 2 ≤ 4 * (p : ℤ) - 3 := by
  have h1 : (htr x) ^ 2 ≤ 4 * (p : ℤ) := by exact_mod_cast htr_sq_le hx
  rcases Int.even_or_odd' (htr x) with ⟨k, hk | hk⟩
  · rw [hk] at h1 ⊢
    have h2 : k ^ 2 ≤ (p : ℤ) := by nlinarith
    have h3 : k ^ 2 ≠ (p : ℤ) := fun h => by
      have h4 : k.natAbs ^ 2 = p := by
        have : ((k.natAbs ^ 2 : ℕ) : ℤ) = p := by rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs, h]
        exact_mod_cast this
      exact (Nat.Prime.prime hp).not_isSquare ⟨k.natAbs, by rw [← h4, pow_two]⟩
    have h5 : k ^ 2 + 1 ≤ (p : ℤ) := by omega
    nlinarith
  · rw [hk] at h1 ⊢
    have e : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [e] at h1 ⊢
    omega

/-- The sine floor of the Hurwitz points of norm `p`: `√(3/(4p))`. -/
def sig (p : ℕ) : ℝ := Real.sqrt (3 / (4 * p))

theorem sig_pos {p : ℕ} (hp : 0 < p) : 0 < sig p := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  exact Real.sqrt_pos.2 (by positivity)

theorem sig_sq (p : ℕ) : sig p ^ 2 = 3 / (4 * p) := Real.sq_sqrt (by positivity)

theorem hurwitzPoint_off_centre {p : ℕ} (hp : p.Prime) : ∀ x ∈ S p, halfReTr (hurwitzPoint p x) ^ 2 ≤ 1 - sig p ^ 2 := by
  intro x hx
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h : ((htr x : ℤ) : ℝ) ^ 2 ≤ 4 * p - 3 := by exact_mod_cast htr_sq_le_sub hp hx
  rw [halfReTr_hurwitzPoint hp.pos hx, sig_sq, div_pow, mul_pow, Real.sq_sqrt hp0.le, div_le_iff₀ (by positivity)]
  have e : (1 - 3 / (4 * (p : ℝ))) * (2 ^ 2 * p) = 4 * p - 3 := by field_simp; ring
  rw [e]; exact h

/-! ## The coefficients -/

/-- **The coefficient of the Hurwitz plaquette weight at spin `n/2`**: the mean of the normalised character. -/
def hurwitzKappa (p n : ℕ) : ℝ := hurwitzMean p (su2Char n) / ((n : ℝ) + 1)

theorem coef_eq_hurwitzKappa {p : ℕ} (hp : 0 < p) (n : ℕ) : coef (S p) (hurwitzPoint p) n = hurwitzKappa p n := by
  rw [coef, hurwitzKappa, hurwitzMean, div_div]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [chiK_eq_su2Char, classAngle_hurwitzPoint hp hx]

theorem hurwitzKappa_eq (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    hurwitzKappa p n = (heckeTr n p : ℝ) / (24 * (p + 1) * Real.sqrt p ^ n * ((n : ℝ) + 1)) := by
  rw [hurwitzKappa, hurwitzMean_su2Char n hp hp2, div_div]

theorem hurwitzKappa_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : hurwitzKappa p 0 = 1 := by
  rw [hurwitzKappa, hurwitzMean_one hp hp2]; simp

theorem abs_hurwitzKappa_le_one (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : |hurwitzKappa p n| ≤ 1 := by
  rw [← coef_eq_hurwitzKappa hp.pos]; exact abs_coef_le_one (S_prime_nonempty hp hp2) n

/-- **The coefficients with no form vanish**: `n` odd or `n ∈ {2, 4, 10}`. -/
theorem hurwitzKappa_eq_zero {n : ℕ} (h : Odd n ∨ n = 2 ∨ n = 4 ∨ n = 10) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    hurwitzKappa p n = 0 := by
  rw [hurwitzKappa, hurwitzMean_eq_zero h hp hp2, zero_div]

/-- **Off the centre**: `|κ_n| ≤ 1/(√(3/(4p)) (n + 1)) = 2√p/(√3 (n + 1))`, with no hypothesis. -/
theorem abs_hurwitzKappa_le_inv (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    |hurwitzKappa p n| ≤ 1 / (sig p * ((n : ℝ) + 1)) := by
  rw [← coef_eq_hurwitzKappa hp.pos]
  exact abs_coef_le_inv (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) n

/-- **Every coefficient with `n ≥ 1` is at most `(1 + √(1 - 3/(4p)))/2 < 1`**, with no hypothesis. -/
theorem abs_hurwitzKappa_le_gap {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    |hurwitzKappa p n| ≤ gapR (sig p) ∧ gapR (sig p) < 1 := by
  rw [← coef_eq_hurwitzKappa hp.pos]
  exact ⟨abs_coef_le_gap (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) hn,
    gapR_lt_one (sig_pos hp.pos)⟩

theorem invDim_le (n : ℕ) : invDim n ≤ n + 1 := by
  rw [← card_invariant n]
  refine (Finset.card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin

/-- **Under Ramanujan**: `|κ_n| ≤ invDim n · 2√p/((p+1)(n+1))`. -/
theorem abs_hurwitzKappa_le_ramanujan {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) :
    |hurwitzKappa p n| ≤ invDim n * (2 * Real.sqrt p) / (((p : ℝ) + 1) * ((n : ℝ) + 1)) := by
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  have hb := heckeTr_le_of_ramanujan h
  rw [rpow_eq_sqrt_pow, pow_succ] at hb
  have hD : (0 : ℝ) < 24 * (p + 1) * Real.sqrt p ^ n * ((n : ℝ) + 1) := by positivity
  rw [hurwitzKappa_eq n hp hp2, abs_div, abs_of_pos hD, div_le_div_iff₀ hD (by positivity)]
  calc _ ≤ 48 * invDim n * (Real.sqrt p ^ n * Real.sqrt p) * (((p : ℝ) + 1) * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

/-- **Under Ramanujan every coefficient is at most `2√p/(p+1)`.** -/
theorem abs_hurwitzKappa_le_walk {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) :
    |hurwitzKappa p n| ≤ 2 * Real.sqrt p / ((p : ℝ) + 1) := by
  refine (abs_hurwitzKappa_le_ramanujan hp hp2 h).trans ?_
  have h1 : (invDim n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast invDim_le n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 0 ≤ 2 * Real.sqrt (p : ℝ) * ((p : ℝ) + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- **The coefficients are the Hecke eigenvalues of level 2** (Eichler's link). -/
theorem hurwitzKappa_forms (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → (hurwitzKappa p n : ℂ) =
        (∑ i, (qExpansion 1 (g i)).coeff p) / ((p + 1) * Real.sqrt p ^ n * (n + 1)) := by
  obtain ⟨g, h1, h2⟩ := hurwitzMean_su2Char_forms n hn
  refine ⟨g, h1, fun p hp hp2 => ?_⟩
  rw [hurwitzKappa, Complex.ofReal_div, h2 p hp hp2, div_div]
  push_cast; rfl

/-! ## The Wilson loops -/

/-- **The Wilson loop** of spin `n/2` through `A` Hurwitz plaquettes (a Haar integral: `ClassStep.loop`). -/
def hurwitzLoop (p n A : ℕ) : ℝ := loop (S p) (hurwitzPoint p) n A

theorem hurwitzLoop_eq {p : ℕ} (hp : 0 < p) (n A : ℕ) : hurwitzLoop p n A = hurwitzKappa p n ^ A := by
  rw [hurwitzLoop, loop_eq, coef_eq_hurwitzKappa hp]

/-- **The loops of half-integer spin vanish** at every area `A ≥ 1`, the fundamental loop (`n = 1`) among them. -/
theorem hurwitz_loop_odd {n : ℕ} (hn : Odd n) {A : ℕ} (hA : 1 ≤ A) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    hurwitzLoop p n A = 0 := by
  rw [hurwitzLoop_eq hp.pos, hurwitzKappa_eq_zero (Or.inl hn) hp hp2, zero_pow (by omega)]

/-- **An area law at every odd prime and every spin, with no hypothesis**: `|W_n(A)| ≤ ((1 + √(1 - 3/(4p)))/2)^A`. -/
theorem hurwitz_loop_gap {n : ℕ} (hn : 1 ≤ n) (A : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    |hurwitzLoop p n A| ≤ gapR (sig p) ^ A ∧ gapR (sig p) < 1 := by
  obtain ⟨h1, h2⟩ := abs_hurwitzKappa_le_gap hn hp hp2
  rw [hurwitzLoop_eq hp.pos, abs_pow]
  exact ⟨pow_le_pow_left₀ (abs_nonneg _) h1 A, h2⟩

/-- **The area law under Ramanujan.** -/
theorem hurwitz_loop_ramanujan {n p : ℕ} (A : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) :
    |hurwitzLoop p n A| ≤ (invDim n * (2 * Real.sqrt p) / (((p : ℝ) + 1) * ((n : ℝ) + 1))) ^ A ∧
      |hurwitzLoop p n A| ≤ (2 * Real.sqrt p / ((p : ℝ) + 1)) ^ A := by
  rw [hurwitzLoop_eq hp.pos, abs_pow]
  exact ⟨pow_le_pow_left₀ (abs_nonneg _) (abs_hurwitzKappa_le_ramanujan hp hp2 h) A,
    pow_le_pow_left₀ (abs_nonneg _) (abs_hurwitzKappa_le_walk hp hp2 h) A⟩

/-- **At `p = 3`, spins 3, 4, 7, with no hypothesis**: the loops are `(1/63)^A`, `(-13/243)^A` and at most `(√3/2)^A`. -/
theorem hurwitz_loop_three (A : ℕ) :
    hurwitzLoop 3 6 A = (1 / 63) ^ A ∧ hurwitzLoop 3 8 A = (-13 / 243) ^ A ∧
      |hurwitzLoop 3 14 A| ≤ (2 * Real.sqrt (3 : ℕ) / (((3 : ℕ) : ℝ) + 1)) ^ A := by
  have h3 : Real.sqrt ((3 : ℕ) : ℝ) ^ 2 = 3 := by rw [Real.sq_sqrt (by positivity)]; norm_num
  have hp := Nat.prime_three
  have h2 : (3 : ℕ) ≠ 2 := by norm_num
  refine ⟨?_, ?_, (hurwitz_loop_ramanujan A hp h2 ramanujanAtTwo_fourteen_three).2⟩
  · rw [hurwitzLoop_eq hp.pos, hurwitzKappa, moment_six_three.1]; norm_num
  · have e : Real.sqrt ((3 : ℕ) : ℝ) ^ 8 = 81 := by
      calc _ = (Real.sqrt ((3 : ℕ) : ℝ) ^ 2) ^ 4 := by ring
        _ = 81 := by rw [h3]; norm_num
    rw [hurwitzLoop_eq hp.pos, hurwitzKappa_eq 8 hp h2, RH.HurwitzWalk.heckeTr_eight_three, e]; norm_num

/-! ## The torus -/

/-- **The partition function of the torus of area `k`**, glued from one plaquette of `k` Hurwitz steps. -/
def hurwitzTorus (p k : ℕ) : ℝ :=
  ∫ b, ∫ a, dens (S p) (hurwitzPoint p) k (a * b * a⁻¹ * b⁻¹) ∂(sunHaar 2) ∂(sunHaar 2)

theorem hurwitzTorus_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hk : 4 ≤ k) :
    hurwitzTorus p k = ∑' n : ℕ, hurwitzKappa p n ^ k := by
  rw [hurwitzTorus, torus_dens (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) hk]
  exact tsum_congr fun n => by rw [coef_eq_hurwitzKappa hp.pos]

theorem summable_hurwitzKappa_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hk : 4 ≤ k) :
    Summable fun n : ℕ => hurwitzKappa p n ^ k := by
  refine Summable.of_norm_bounded (summable_tb0 (sig p) k) fun n => ?_
  have h := norm_term_le (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) hk n
  rw [coef_eq_hurwitzKappa hp.pos] at h
  rw [Real.norm_eq_abs, abs_pow]
  refine le_trans ?_ h
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact le_mul_of_one_le_left (by positivity) h1

/-- **The torus partition function is a sum over the Hecke eigenforms of level 2, all weights together**: there are
normalized eigenforms `g_{n,i}` of weight `n + 2` on `Γ₀(2)`, `i < invDim n`, with, at every odd prime `p` and area `k ≥ 4`,
`Z_p(k) = 1 + ∑_{n ≥ 1} (∑_i a_{g_{n,i}}(p)/((p+1) √pⁿ (n+1)))^k`. -/
theorem hurwitz_torus :
    ∃ g : (n : ℕ) → Fin (invDim (n + 1)) → CuspForm (Gamma0 2) (((n + 1 : ℕ) : ℤ) + 2),
      (∀ n i, IsNormalizedEigenformWt (((n + 1 : ℕ) : ℤ) + 2) 2 (g n i)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ k : ℕ, 4 ≤ k → (hurwitzTorus p k : ℂ) =
        1 + ∑' n : ℕ, ((∑ i, (qExpansion 1 (g n i)).coeff p) /
          ((p + 1) * Real.sqrt p ^ (n + 1) * (((n + 1 : ℕ) : ℂ) + 1))) ^ k := by
  choose g h1 h2 using fun n : ℕ => hurwitzKappa_forms (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  refine ⟨g, h1, fun p hp hp2 k hk => ?_⟩
  rw [hurwitzTorus_eq hp hp2 hk, (summable_hurwitzKappa_pow hp hp2 hk).tsum_eq_zero_add, hurwitzKappa_zero hp hp2, one_pow,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_pow, h2 n p hp hp2]

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.hurwitzKappa_forms
#print axioms RH.HurwitzGauge.hurwitz_loop_odd
#print axioms RH.HurwitzGauge.hurwitz_loop_gap
#print axioms RH.HurwitzGauge.hurwitz_loop_ramanujan
#print axioms RH.HurwitzGauge.hurwitz_loop_three
#print axioms RH.HurwitzGauge.hurwitz_torus
