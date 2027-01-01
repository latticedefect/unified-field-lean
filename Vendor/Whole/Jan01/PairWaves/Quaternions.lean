import Vendor.Whole.Jan01.PairWaves.Pair
import Vendor.Whole.Dec30.WaysJoins.HurwitzStars

/-!
# The two bodies' wave from one number on each Hurwitz quaternion

Tom, 2027-01-01: "we just derived from number thoery", "chase it expand it and conectit". `RH.WaysJoins.einstein_on_star` says that on the Hurwitz quaternions of any one norm Einstein's weak equation is one number along each. Here the wave of two circling bodies hangs on it.

* `turned x = (i x₀, x₁, x₂, x₃)`: the quaternion with the sign of time turned, as everywhere in `WaysJoins`.
* **`lorentz_on_star`**: for real symmetric `Ric`, `T`: `Ric(x, x) − ⅓ m tr Ric = κ (T(x, x) − ⅙ m tr T)` for all turned Hurwitz quaternions `x` of norm `m`, exactly if `Ric − ½ η tr Ric = κ T`. Any one norm `m > 0` does, so the 24 units do.
* **`star_is_wave`**: for a field with `∂^a H_ab = 0` that law, with `κ = 8π` and the first-order Ricci tensor, is the wave equation `□ H_ab = −16π T_ab`.
* **`bodies_on_star`**: the field that Newton's bodies send out obeys the law on the quaternions of every norm, at every event. **`quaternions_give_the_pair`**: so for Kepler's pair: the law on the 24 units at every event, and far away the wave at twice the orbit's rate with the size `4 m₀m₁/r`.

**What it teaches.** Einstein's equation is ten numbers at an event. The quaternions of one norm are enough directions to see all ten, and they are so evenly spread, to the fourth power, that one rule with the same two fractions ⅓ and ⅙ does for each. That evenness is the number theory (`star_round`): no form of the second or the fourth degree is kept by the 24 units.

**Triviality check.** `lorentz_on_star` is `einstein_on_star` twice, for the real and the imaginary part. `star_is_wave` is `lorenz_ricci`. The join is that the same law carries the source.

**What it is not.** A derivation of Einstein's law from the primes: the law on the quaternions is equivalent to it and is not proved from arithmetic alone. Of the solutions of the law the one that runs outwards is chosen.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

noncomputable section

namespace RH.PairWaves

open Matrix RH.DLadder.Four RH.WaysJoins RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised RH.ColeyProblems RH.ShrinkingPair

/-- A Hurwitz quaternion with the sign of time turned. -/
def turned (x : ℌ) : Fin 4 → ℂ := ![Complex.I * ((qr x 0 : ℚ) : ℝ), ((qr x 1 : ℚ) : ℝ), ((qr x 2 : ℚ) : ℝ), ((qr x 3 : ℚ) : ℝ)]

/-- A real matrix on such a vector. -/
def onVec (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℂ) : ℂ := ∑ a, ∑ b, (M a b : ℂ) * v a * v b

/-- The trace with the flat metric. -/
def flatTrace (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ∑ a, sg a * M a a

/-- The part that is real on a turned quaternion. -/
def evenPart (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => if a = 0 ∧ b = 0 then -M 0 0 else if a = 0 ∨ b = 0 then 0 else M a b

/-- The part that is imaginary. -/
def oddPart (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => if (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) then M a b else 0

def realVec (x : ℌ) : Fin 4 → ℝ := fun a => ((qr x a : ℚ) : ℝ)

theorem onVec_turned (M : Matrix (Fin 4) (Fin 4) ℝ) (x : ℌ) : onVec M (turned x) = ((realVec x ⬝ᵥ (evenPart M *ᵥ realVec x) : ℝ) : ℂ) + ((realVec x ⬝ᵥ (oddPart M *ᵥ realVec x) : ℝ) : ℂ) * Complex.I := by
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp [onVec, turned, evenPart, oddPart, dotProduct, mulVec, Fin.sum_univ_four, realVec]
  linear_combination (M 0 0 : ℂ) * (qr x 0 : ℂ) ^ 2 * i2

theorem even_trace (M : Matrix (Fin 4) (Fin 4) ℝ) : (evenPart M).trace = flatTrace M := by
  simp [evenPart, flatTrace, Matrix.trace, Fin.sum_univ_four, sg]

theorem odd_trace (M : Matrix (Fin 4) (Fin 4) ℝ) : (oddPart M).trace = 0 := by
  simp [oddPart, Matrix.trace]

theorem even_symm {M : Matrix (Fin 4) (Fin 4) ℝ} (h : Mᵀ = M) : (evenPart M)ᵀ = evenPart M := by
  ext a b
  have e : M b a = M a b := congrFun (congrFun h a) b
  simp only [evenPart, Matrix.transpose_apply, Matrix.of_apply, e, and_comm, or_comm]

theorem odd_symm {M : Matrix (Fin 4) (Fin 4) ℝ} (h : Mᵀ = M) : (oddPart M)ᵀ = oddPart M := by
  ext a b
  have e : M b a = M a b := congrFun (congrFun h a) b
  simp only [oddPart, Matrix.transpose_apply, Matrix.of_apply, e]
  congr 1; simp only [eq_iff_iff]; tauto

/-- The law on the quaternions of norm `m`: one number on each. -/
def StarLaw (m : ℕ) (Ric T : Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) : Prop :=
  ∀ x ∈ S m, onVec Ric (turned x) - (1 / 3 * m * flatTrace Ric : ℝ) = κ * (onVec T (turned x) - (1 / 6 * m * flatTrace T : ℝ))

/-- **Einstein's weak equation in space and time is one number on each Hurwitz quaternion of any one norm.** -/
theorem lorentz_on_star {m : ℕ} (hm : 0 < m) {Ric T : Matrix (Fin 4) (Fin 4) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    StarLaw m Ric T κ ↔ ∀ k j, Ric k j - 1 / 2 * flatTrace Ric * (if k = j then sg k else 0) = κ * T k j := by
  have re := einstein_on_star hm (even_symm hR) (even_symm hT) κ
  have im := einstein_on_star hm (odd_symm hR) (odd_symm hT) κ
  rw [odd_trace, odd_trace] at im
  rw [even_trace, even_trace] at re
  have split : StarLaw m Ric T κ ↔ (∀ x ∈ S m, realVec x ⬝ᵥ (evenPart Ric *ᵥ realVec x) - 1 / 3 * m * flatTrace Ric = κ * (realVec x ⬝ᵥ (evenPart T *ᵥ realVec x) - 1 / 6 * m * flatTrace T)) ∧
      ∀ x ∈ S m, realVec x ⬝ᵥ (oddPart Ric *ᵥ realVec x) - 1 / 3 * m * 0 = κ * (realVec x ⬝ᵥ (oddPart T *ᵥ realVec x) - 1 / 6 * m * 0) := by
    rw [← forall₂_and]
    refine forall₂_congr fun x _ => ?_
    rw [onVec_turned, onVec_turned, Complex.ext_iff]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
  rw [split]
  refine (and_congr re im).trans ?_
  constructor
  · rintro ⟨a, b⟩ k j
    have a' := congrFun (congrFun a k) j
    have b' := congrFun (congrFun b k) j
    simp only [evenPart, oddPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero] at a' b'
    fin_cases k <;> fin_cases j <;> simp [sg] at a' b' ⊢ <;> linarith
  · intro h
    constructor
    · ext k j
      have h' := h k j
      have h0 := h 0 0
      simp only [evenPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
      fin_cases k <;> fin_cases j <;> simp [sg] at h' h0 ⊢ <;> linarith
    · ext k j
      have h' := h k j
      simp only [oddPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero]
      fin_cases k <;> fin_cases j <;> simp [sg] at h' ⊢ <;> linarith

/-- The first-order Ricci tensor as a matrix. -/
def ricMat (h : MetricField 4) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k j => linRicci (eta 4) h k j p

/-- **On a field with `∂^a H_ab = 0` the law on the quaternions is the wave equation with the source.** -/
theorem star_is_wave {m : ℕ} (hm : 0 < m) {H : MetricField 4} {p : Coord 4} (hs : ∀ q, (H q).IsSymm) (hH : ∀ a b, ContDiffAt ℝ 2 (fun q => H q a b) p)
    (hg : ∀ k b, ∑ a, sg a * coordPartial k (coordPartial a fun q => H q a b) p = 0) {T : Matrix (Fin 4) (Fin 4) ℝ} (hT : Tᵀ = T) :
    StarLaw m (ricMat (unbar H) p) T (8 * Real.pi) ↔ ∀ k j, ∑ c, sg c * coordPartial c (coordPartial c fun q => H q k j) p = -(16 * Real.pi * T k j) := by
  set B : Fin 4 → Fin 4 → ℝ := fun k j => ∑ c, sg c * coordPartial c (coordPartial c fun q => H q k j) p with hB
  have R : ∀ k j, ricMat (unbar H) p k j = -(1 / 2) * (B k j - (if k = j then sg k / 2 else 0) * ∑ c, sg c * B c c) := fun k j => lorenz_ricci hH hg k j
  have Bs : ∀ k j, B k j = B j k := fun k j => by
    have e : (fun q => H q k j) = fun q => H q j k := funext fun q => (hs q).apply j k
    simp only [hB, e]
  have sy : (ricMat (unbar H) p)ᵀ = ricMat (unbar H) p := by
    ext k j; rw [Matrix.transpose_apply, R, R, Bs j k]
    by_cases h : k = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  have sq : ∀ a, sg a * sg a = 1 := fun a => by unfold sg; split_ifs <;> norm_num
  have tr : flatTrace (ricMat (unbar H) p) = 1 / 2 * ∑ c, sg c * B c c := by
    have e : ∀ a, sg a * ricMat (unbar H) p a a = -(1 / 2) * (sg a * B a a) + 1 / 4 * ∑ c, sg c * B c c := fun a => by rw [R, if_pos rfl]; linear_combination (1 / 4 * ∑ c, sg c * B c c) * sq a
    simp only [flatTrace, e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [lorentz_on_star hm sy hT]
  refine forall₂_congr fun k j => ?_
  rw [R, tr]
  have pi0 := Real.pi_pos
  show _ ↔ B k j = _
  constructor
  · intro h; split_ifs at h <;> linarith
  · intro h; split_ifs <;> linarith

/-! ## The bodies -/

/-- **The field of a kept source obeys the law on the quaternions of every norm**, at every event. -/
theorem sent_on_star {T : MetricField 4} (hT : Stress T) {m : ℕ} (hm : 0 < m) (p : Coord 4) : StarLaw m (ricMat (unbar (sent T)) p) (T p) (8 * Real.pi) :=
  (star_is_wave hm (sent_isSymm hT) (fun a b => sent_two hT a b p) (fun k b => sent_lorenz hT k b p) (hT.symm p)).2 fun k j => sent_wave hT k j p

/-- **Newton's bodies on the quaternions**: the field that they send out obeys the law on every star. -/
theorem bodies_on_star {N : ℕ} {m : Fin N → ℝ} {χ : Coord 3 → ℝ} {x : ℝ → Fin N → E3} (hχ : Shape χ) (hx : Moves m x) (hB : Bounded x) {k : ℕ} (hk : 0 < k) (p : Coord 4) :
    StarLaw k (ricMat (unbar (sent (bodies m χ x))) p) (bodies m χ x p) (8 * Real.pi) := sent_on_star (bodies_stress hχ hx hB) hk p

/-- **From one number on each of the 24 units to the wave of the two bodies.** For Kepler's pair there is a field that obeys the law on the 24 Hurwitz units at every event, with the two bodies as the source, and far away in every direction it is the wave at twice the orbit's rate, `−4 m₀m₁/r` times the cosine and the sine, up to a constant times `Ω`. -/
theorem quaternions_give_the_pair {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) {χ : Coord 3 → ℝ} (hχ : Shape χ) : ∃ C : ℝ, ∀ r Ω : ℝ, 0 < r → 0 < Ω → Ω ^ 2 * r ^ 3 = m 0 + m 1 →
    ∃ H : MetricField 4, (∀ p, StarLaw 1 (ricMat (unbar H) p) (pairStress m χ r Ω p) (8 * Real.pi)) ∧
      ∀ n, Unit3 n → ∀ t : ℝ, ∃ L : Fin 3 → Fin 3 → ℝ, (∀ i j, Filter.Tendsto (fun R : ℝ => R * H (ev (t + R) (R • n)) i.succ j.succ) Filter.atTop (nhds (L i j))) ∧
        |(L 0 0 - L 1 1) / 2 - -(4 * m 0 * m 1 / r * Real.cos (2 * Ω * t))| ≤ C * Ω ∧ |L 0 1 - -(4 * m 0 * m 1 / r * Real.sin (2 * Ω * t))| ≤ C * Ω := by
  obtain ⟨C, h⟩ := above_the_orbit hm hχ
  refine ⟨C, fun r Ω hr hΩ hk => ⟨sent (pairStress m χ r Ω), fun p => ?_, fun n hn t => ⟨fun i j => arrives (pairStress m χ r Ω) n i j t, fun i j => sent_arrives (pair_stress hm hχ hr hk) hn i j t, h r Ω hr hΩ hk n hn t⟩⟩⟩
  exact sent_on_star (pair_stress hm hχ hr hk) one_pos p

end RH.PairWaves

end

#print axioms RH.PairWaves.lorentz_on_star
#print axioms RH.PairWaves.star_is_wave
#print axioms RH.PairWaves.bodies_on_star
#print axioms RH.PairWaves.quaternions_give_the_pair
