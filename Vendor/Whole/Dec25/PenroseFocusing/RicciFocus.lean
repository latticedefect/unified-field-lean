import Vendor.Whole.Dec25.PenroseFocusing.Focusing
import Vendor.Whole.Dec25.VortexJoins.RoundThree
import Vendor.Whole.Dec25.VortexJoins.FrobeniusMass

/-!
# The Ricci flow and the focusing of light are one equation

Tom, 2026-12-25: "there should be ricci flow here".

**What the tree had.** The Ricci flow `∂_t g = −2 Ric` as an equation on metric fields, `RH.VortexJoins.IsRicciFlow`, with an Einstein
metric `Ric = λ g` flowing as `(1 − 2λt) g` (`isRicciFlow_of_isEinstein`), the three-sphere gone at `t = 1/4`
(`roundThree_posDef_iff`), the target of gravity growing (`gowdyTarget_ricciFlow`), Kerr standing still (`kerr_fixed`); the widening
step as a Ricci time (`RH.WidenRicci.ricciTime`); the mass of a Frobenius turn, `(4q − a²)/q` (`higgsMass_turnOf'`). And
`RH.PenroseFocusing.focusing`: `ρ' ≥ ρ²`, `ρ(0) > 0` cannot be followed for `1/ρ(0)`.

* **`einstein_flow_is_ray`**: along the flow of an Einstein metric twice the curvature, `ρ = 2λ(t)`, solves `ρ' = ρ²`, the equation of a
  bundle of light in empty space. `flow_position`: its position `−1/ρ` moves as `−1/(2λ) + t`: flow time is length along the ray.
  `flow_ends_iff`: positive curvature focuses in the future, negative curvature came from a focus in the past, zero never.
  `halfPlane_position`: for the half-plane of the waves the position is `½ + t`, and `λ²/2` at the Ricci time of the dilation `λ`.
* **`ricci_life`** and **`bundle_life`** are one proof, `trace_focus`: a homogeneous Ricci flow (`R' = 2|Ric|²`) in dimension `n` lasts less than
  `n/(2R(0))`, and a bundle of rays with `B' = B² + Q`, `B` symmetric, `tr Q ≥ 0`, lasts less than `n/tr B(0)`. `sphere_life`: the three-sphere
  (`R = 6`) attains `3/12 = 1/4`. `trace_sq_split`: a rotation of the bundle counts against the focus. The Ricci tensor is symmetric, so a
  flowing space has nothing to turn.
* `cone_iff`, **`ricci_on_null`**: the flow of an Einstein metric keeps every light cone, and `Ric(k, k) = 0` on light. In a geometry of
  light cones alone, which is Penrose's, that flow cannot be seen.
* **`forever_iff`**: with a steady source, `y' = y² − λy + q` has a solution for all time exactly when `4q ≤ λ²`. `horizon_flow`: the right side
  is `4Δ` of the eigenvalue's hole, so what stands still is a horizon. `energy_is_mass`: the source left after completing the square is
  `q/4` times the mass of the Frobenius turn. `life_of_energy`: a source `b²` ends every solution before `π/b`.
* **`frobenius_life`**: for `y² = x³ − x` at a prime `p ≡ 1 mod 4` the Frobenius is `A + Bi`, `p = A² + B²`, the equation is
  `y' = (y − A)² + B²`, and every solution ends before `π/2`, whatever the prime, because `B` is even and not zero.

**Triviality check.** `einstein_flow_is_ray` is one line on `isEinstein_smul`; the content is in the theorems used and in the reading.
`trace_focus` is Cauchy–Schwarz and `focusing`. `forever_iff` is a statement about solutions, but its criterion is the sign of the
discriminant, as in every form of Ramanujan's bound: no progress on that bound. The `π/2` rests on `frob_mass_eq_sq`, that is on `8 ∣ #E`.

What is not here: `R' = 2|Ric|²` is the evolution of the scalar curvature when it is constant in space, taken as a hypothesis, not derived
from `IsRicciFlow`; for a general metric there is a Laplacian and Hamilton's maximum principle. No relation between the flow time of a
metric and the length along a ray inside that same metric is claimed; they obey one equation. `y' = y² − λy + q` is a model: no metric
with that flow is constructed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseFocusing

open Real Set RH.GravityLaw RH.VortexJoins

/-! ## 1. Einstein metrics: the flow is a ray -/

/-- Twice the curvature along the flow solves `ρ' = ρ²`. -/
theorem curvature_sachs {lam t : ℝ} (h : 1 - 2 * lam * t ≠ 0) :
    HasDerivAt (fun s => 2 * (lam / (1 - 2 * lam * s))) ((2 * (lam / (1 - 2 * lam * t))) ^ 2) t := by
  refine (((hasDerivAt_const t lam).fun_div (hasDerivAt_factor lam t) h).const_mul 2).congr_deriv ?_
  field_simp
  ring

/-- **The Ricci flow of an Einstein metric is a ray of light.** `(1 − 2λt) g` solves the flow, at the time `t` it is Einstein with the
constant `λ/(1 − 2λt)`, and twice that constant solves `ρ' = ρ²`. -/
theorem einstein_flow_is_ray {n : ℕ} {g : MetricField n} {lam : ℝ} {U : Set (Coord n)} (h : IsEinstein g lam U) :
    IsRicciFlow (homothety g lam) {t | 1 - 2 * lam * t ≠ 0} U ∧ ∀ t, 1 - 2 * lam * t ≠ 0 →
      IsEinstein (homothety g lam t) (lam / (1 - 2 * lam * t)) U ∧
        HasDerivAt (fun s => 2 * (lam / (1 - 2 * lam * s))) ((2 * (lam / (1 - 2 * lam * t))) ^ 2) t :=
  ⟨isRicciFlow_of_isEinstein h, fun _ ht => ⟨isEinstein_smul ht h, curvature_sachs ht⟩⟩

/-- **Flow time is length along the ray**: the position `−1/ρ` moves as `−1/(2λ) + t`. -/
theorem flow_position {lam t : ℝ} (hl : lam ≠ 0) (h : 1 - 2 * lam * t ≠ 0) :
    -1 / (2 * (lam / (1 - 2 * lam * t))) = -1 / (2 * lam) + t := by
  field_simp
  ring

/-- **Positive curvature focuses**: the flow of an Einstein metric comes to an end at a positive time exactly when `λ > 0`. -/
theorem flow_ends_iff (lam : ℝ) : (∃ t > 0, 1 - 2 * lam * t = 0) ↔ 0 < lam := by
  constructor
  · rintro ⟨t, ht, h⟩
    by_contra hl
    have : lam * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hl) ht.le
    linarith
  · intro h
    exact ⟨1 / (2 * lam), by positivity, by field_simp; ring⟩

/-- **The half-plane of the waves stands at `½ + t`**, and at `λ²/2` at the Ricci time of the dilation `λ`. -/
theorem halfPlane_position {t : ℝ} (h : t ≠ -1 / 2) : -1 / (2 * (-1 / (1 + 2 * t))) = 1 / 2 + t := by
  have h1 : 1 + 2 * t ≠ 0 := fun h0 => h (by linarith)
  field_simp

theorem halfPlane_position_dilation (l : ℝ) : 1 / 2 + RH.WidenRicci.ricciTime l = l ^ 2 / 2 := by
  have := RH.WidenRicci.one_add_two_ricciTime l
  linarith

/-- **The three-sphere of the tree lives exactly Penrose's bound** `1/ρ(0)`, `ρ(0) = 2·2`. -/
theorem sphere_life (t : ℝ) (p : Coord 3) : ((1 - 4 * t) • roundThree p).PosDef ↔ t < 1 / (2 * 2) := by
  rw [roundThree_posDef_iff]
  norm_num

/-! ## 2. One proof for spaces and for light -/

section Trace

variable {n : ℕ}

theorem sq_trace_le (A : Matrix (Fin n) (Fin n) ℝ) : (∑ i, A i i) ^ 2 ≤ n * ∑ i, ∑ j, A i j ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => A i i)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg n))
  exact Finset.single_le_sum (f := fun j => A i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- **The common step**: a trace whose rate is at least `c Σ A_ij²` lasts less than `n/(c · trace(0))`. -/
theorem trace_focus {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T' : ℝ → ℝ} {c L : ℝ} (hn : 0 < n) (hc : 0 < c) (hL : 0 ≤ L)
    (hd : ∀ s ∈ Icc 0 L, HasDerivAt (fun s => ∑ i, A s i i) (T' s) s)
    (hR : ∀ s ∈ Icc 0 L, c * ∑ i, ∑ j, A s i j ^ 2 ≤ T' s) (h0 : 0 < ∑ i, A 0 i i) : L < n / (c * ∑ i, A 0 i i) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := focusing (f := fun s => c / n * ∑ i, A s i i) (f' := fun s => c / n * T' s) hL
    (fun s hs => (hd s hs).const_mul _) (fun s hs => ?_) (by positivity)
  · refine h.trans_eq ?_
    field_simp
  · have h1 := sq_trace_le (A s)
    have h2 := hR s hs
    have h3 : c * (∑ i, A s i i) ^ 2 ≤ n * T' s := by
      calc c * (∑ i, A s i i) ^ 2 ≤ c * (n * ∑ i, ∑ j, A s i j ^ 2) := mul_le_mul_of_nonneg_left h1 hc.le
        _ = n * (c * ∑ i, ∑ j, A s i j ^ 2) := by ring
        _ ≤ n * T' s := mul_le_mul_of_nonneg_left h2 hn'.le
    calc (c / n * ∑ i, A s i i) ^ 2 = c / n ^ 2 * (c * (∑ i, A s i i) ^ 2) := by field_simp
      _ ≤ c / n ^ 2 * (n * T' s) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = c / n * T' s := by field_simp

/-- **A homogeneous Ricci flow of positive scalar curvature ends**: with `R = tr Ric` and `R' = 2|Ric|²` in dimension `n`, it lasts less
than `n/(2R(0))`. -/
theorem ricci_life {Ric : ℝ → Matrix (Fin n) (Fin n) ℝ} {L : ℝ} (hn : 0 < n) (hL : 0 ≤ L)
    (hd : ∀ s ∈ Icc 0 L, HasDerivAt (fun s => ∑ i, Ric s i i) (2 * ∑ i, ∑ j, Ric s i j ^ 2) s) (h0 : 0 < ∑ i, Ric 0 i i) :
    L < n / (2 * ∑ i, Ric 0 i i) :=
  trace_focus hn two_pos hL hd (fun _ _ => le_rfl) h0

/-- **A bundle of rays that begins to converge ends**: with `B' = B² + Q`, `B` symmetric and `tr Q ≥ 0`, in `n` directions across the ray, it
lasts less than `n/tr B(0)`. -/
theorem bundle_life {B Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {L : ℝ} (hn : 0 < n) (hL : 0 ≤ L)
    (hd : ∀ s ∈ Icc 0 L, ∀ i j, HasDerivAt (fun s => B s i j) ((B s * B s + Q s) i j) s)
    (hB : ∀ s ∈ Icc 0 L, ∀ i j, B s i j = B s j i) (hQ : ∀ s ∈ Icc 0 L, 0 ≤ ∑ i, Q s i i) (h0 : 0 < ∑ i, B 0 i i) :
    L < n / ∑ i, B 0 i i := by
  have h := trace_focus (A := B) (T' := fun s => ∑ i, (B s * B s + Q s) i i) (c := 1) hn one_pos hL
    (fun s hs => HasDerivAt.fun_sum fun i _ => hd s hs i i) (fun s hs => ?_) h0
  · rwa [one_mul] at h
  · have e : ∑ i, (B s * B s) i i = ∑ i, ∑ j, B s i j ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← hB s hs i j]; ring
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
    rw [e, one_mul]
    linarith [hQ s hs]

/-- **Rotation counts against the focus**: `tr B²` is the square of the symmetric part less the square of the turning part. -/
theorem trace_sq_split (B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, (B * B) i i = ∑ i, ∑ j, ((B i j + B j i) / 2) ^ 2 - ∑ i, ∑ j, ((B i j - B j i) / 2) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## 3. Light does not see the flow of an Einstein metric -/

/-- The flow of an Einstein metric keeps every light cone. -/
theorem cone_iff {g : MetricField n} {lam t : ℝ} (h : 1 - 2 * lam * t ≠ 0) (p : Coord n) (k : Fin n → ℝ) :
    ∑ i, ∑ j, homothety g lam t p i j * k i * k j = 0 ↔ ∑ i, ∑ j, g p i j * k i * k j = 0 := by
  have e : ∑ i, ∑ j, homothety g lam t p i j * k i * k j = (1 - 2 * lam * t) * ∑ i, ∑ j, g p i j * k i * k j := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [homothety, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e, mul_eq_zero, or_iff_right h]

/-- **The Ricci tensor of an Einstein metric vanishes on light**: `Ric(k, k) = λ g(k, k) = 0`. -/
theorem ricci_on_null {g : MetricField n} {lam : ℝ} {U : Set (Coord n)} (h : IsEinstein g lam U) {p : Coord n} (hp : p ∈ U)
    {k : Fin n → ℝ} (hk : ∑ i, ∑ j, g p i j * k i * k j = 0) : ∑ i, ∑ j, ricci g i j p * k i * k j = 0 := by
  have e : ∑ i, ∑ j, ricci g i j p * k i * k j = lam * ∑ i, ∑ j, g p i j * k i * k j := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h p hp i j]
    ring
  rw [e, hk, mul_zero]

end Trace

/-! ## 4. With a steady source: horizons, mass, Frobenius -/

/-- **A positive source ends everything**: a solution of `z' = z² + b²`, `b > 0`, lasts less than `π/b`, whatever its start. -/
theorem life_of_energy {z : ℝ → ℝ} {b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L) (hd : ∀ s ∈ Icc 0 L, HasDerivAt z (z s ^ 2 + b ^ 2) s) :
    L < π / b := by
  have h1 : ∀ s ∈ Icc 0 L, HasDerivAt (fun s => arctan (z s / b) - b * s) 0 s := fun s hs => by
    refine ((((hd s hs).div_const b).arctan).sub ((hasDerivAt_id' s).const_mul b)).congr_deriv ?_
    have : b ^ 2 + z s ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h2 := constant_of_has_deriv_right_zero (f := fun s => arctan (z s / b) - b * s) (a := 0) (b := L)
    (fun s hs => (h1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h1 s (Ico_subset_Icc_self hs)).hasDerivWithinAt) L (right_mem_Icc.2 hL)
  simp only [mul_zero, sub_zero] at h2
  have h3 := arctan_lt_pi_div_two (z L / b)
  have h4 := neg_pi_div_two_lt_arctan (z 0 / b)
  rw [lt_div_iff₀ hb]
  linarith

/-- **Something lasts forever exactly when `4q ≤ λ²`**: `y' = y² − λy + q` has a solution on the whole line iff it has a steady one. -/
theorem forever_iff (l q : ℝ) : (∃ y : ℝ → ℝ, ∀ t, HasDerivAt y (y t ^ 2 - l * y t + q) t) ↔ 4 * q ≤ l ^ 2 := by
  constructor
  · rintro ⟨y, hy⟩
    by_contra h
    have hp : 0 < q - l ^ 2 / 4 := by linarith [not_le.1 h]
    have hb := sqrt_pos.2 hp
    have hz : ∀ s ∈ Icc 0 (π / √(q - l ^ 2 / 4)),
        HasDerivAt (fun s => y s - l / 2) ((y s - l / 2) ^ 2 + √(q - l ^ 2 / 4) ^ 2) s := fun s _ => by
      refine ((hy s).sub_const _).congr_deriv ?_
      rw [sq_sqrt hp.le]
      ring
    exact lt_irrefl _ (life_of_energy hb (by positivity) hz)
  · intro h
    refine ⟨fun _ => (l + √(l ^ 2 - 4 * q)) / 2, fun t => (hasDerivAt_const t _).congr_deriv ?_⟩
    have := sq_sqrt (sub_nonneg.2 h)
    linear_combination (-1 / 4 : ℝ) * this

/-- **What stands still is a horizon**: the right side is `4Δ` of the hole `M = λ/4`, `a = √q/2` at `r = y/2`. -/
theorem horizon_flow {q : ℝ} (hq : 0 ≤ q) (l y : ℝ) :
    y ^ 2 - l * y + q = 4 * RH.GravityLaw.Horizon.Del (l / 4) (√q / 2) (y / 2) := by
  unfold RH.GravityLaw.Horizon.Del
  rw [div_pow, div_pow, sq_sqrt hq]
  ring

/-- **The source is the mass of the Frobenius turn**: `q − a²/4 = (q/4) · mass`. -/
theorem energy_is_mass {a q : ℝ} (hq : 0 < q) (h : a ^ 2 ≤ 4 * q) :
    q - a ^ 2 / 4 = q / 4 * RH.HiggsTorus.higgsMass (turnOf a q) := by
  rw [higgsMass_turnOf' hq h]
  field_simp

/-- **On `y² = x³ − x` every solution ends before `π/2`, whatever the prime `p ≡ 1 mod 4`.** With `a` the trace of Frobenius the equation is
`y' = y² − a y + p = (y − A)² + B²`, `p = A² + B²`, and `B` is even and not zero. -/
theorem frobenius_life {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Fact (ringChar F ≠ 2)] (hp : (Fintype.card F).Prime)
    (h4 : Fintype.card F % 4 = 1) {y : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ s ∈ Icc 0 L, HasDerivAt y (y s ^ 2 - ((RH.CongruentNumber.trace (RH.CongruentNumber.shortCurve (-1 : F) 0) : ℤ) : ℝ) * y s +
      (Fintype.card F : ℝ)) s) : L < π / 2 := by
  obtain ⟨A, B, h, ht, -, hB, -⟩ := frob_mass_eq_sq h4 (F := F)
  have hB0 : B ≠ 0 := by
    rintro rfl
    have h1 : ((Fintype.card F : ℕ) : ℤ) = A * A := by rw [← h]; ring
    have h2 : Fintype.card F = A.natAbs * A.natAbs := by
      have := congrArg Int.natAbs h1
      rwa [Int.natAbs_natCast, Int.natAbs_mul] at this
    exact Irreducible.not_isSquare hp ⟨_, h2⟩
  have hB2 : (2 : ℝ) ≤ |(B : ℝ)| := by
    obtain ⟨m, rfl⟩ := hB
    have hm : m ≠ 0 := by rintro rfl; simp at hB0
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
    have h2 : (2 : ℤ) ≤ |m + m| := by rw [← two_mul, abs_mul]; norm_num; linarith
    exact_mod_cast h2
  have hb : 0 < |(B : ℝ)| := by linarith
  have hq : (Fintype.card F : ℝ) = (A : ℝ) ^ 2 + (B : ℝ) ^ 2 := by exact_mod_cast h.symm
  have h5 := life_of_energy (z := fun s => y s - A) hb hL fun s hs => by
    refine ((hd s hs).sub_const _).congr_deriv ?_
    rw [ht, hq, sq_abs]
    push_cast
    ring
  exact h5.trans_le (div_le_div_of_nonneg_left pi_pos.le two_pos hB2)

end RH.PenroseFocusing

#print axioms RH.PenroseFocusing.einstein_flow_is_ray
#print axioms RH.PenroseFocusing.flow_position
#print axioms RH.PenroseFocusing.flow_ends_iff
#print axioms RH.PenroseFocusing.halfPlane_position_dilation
#print axioms RH.PenroseFocusing.sphere_life
#print axioms RH.PenroseFocusing.ricci_life
#print axioms RH.PenroseFocusing.bundle_life
#print axioms RH.PenroseFocusing.trace_sq_split
#print axioms RH.PenroseFocusing.cone_iff
#print axioms RH.PenroseFocusing.ricci_on_null
#print axioms RH.PenroseFocusing.life_of_energy
#print axioms RH.PenroseFocusing.forever_iff
#print axioms RH.PenroseFocusing.horizon_flow
#print axioms RH.PenroseFocusing.energy_is_mass
#print axioms RH.PenroseFocusing.frobenius_life
