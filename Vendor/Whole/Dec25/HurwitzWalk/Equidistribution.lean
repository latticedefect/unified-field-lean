import Vendor.Whole.Dec25.HurwitzWalk.Photon

/-!
# The Hurwitz walk, W5: the gap, and equidistribution of the Hurwitz points on `SU(2)` for class functions

**Used by name.** From this folder: `step`, `norm_eigenval_prime_le`, `norm_eigenval_eq_of_smul`,
`smul_of_norm_eigenval_eq` (`Unitary.lean`); `RamanujanAtTwo`, `rpow_eq_sqrt_pow`, `ramanujanAtTwo_six_three`,
`ramanujanAtTwo_eight_three`, `ramanujanAtTwo_fourteen_three`, `ramanujanAtTwo_of_invDim_eq_zero` (`Ramanujan.lean`);
`roots_norm_iff`, `norm_le_iff_sq` (`Shapes.lean`); `heckeTr_zero`, `eigenval_zero_prime` (`Photon.lean`). Part C:
`eigenval_prime_pow`, `heckeTr_eq_sum_invariant`, `card_invariant`; Part A: `heckeTr`, `htr`, `invDim`,
`heckeTr_eq_zero`, `invDim_eq_zero_iff`. `RH.RankinPower.symSum`, `RH.RankinPower.symSum_succ`
(`Vendor/Whole/Dec18/TurokCmHartnollMp/RankinPower.lean`); `RH.DLadder.Four.card_S_eq_vendored`, `Fo`.
Mathlib's `tendsto_pow_const_div_const_pow_of_one_lt`, `squeeze_zero_norm`.

**Here (new).**
* `WalkGap n p` (target 2): the trivial bound is strict on every invariant eigenvector. **`walkGap_iff`**: at an odd
  prime it fails exactly when some invariant eigenvector is moved by every step of norm `p` by one and the same scalar.
  **`walkGap_of_ramanujan`**: Ramanujan gives it (`2√p < p + 1`). Proved cases: `walkGap_six_three`, `walkGap_eight_three`,
  `walkGap_fourteen_three`, and the vacuous `walkGap_of_invDim_eq_zero`. **`not_walkGap_zero`**: at spin 0 it fails (the
  photon reaches the bound). The general case is NOT proved here: it needs that no nonzero form of degree `n ≥ 1` fixed by
  the 24 units is an eigenvector of every `x/√p`, `x ∈ S p`, with one eigenvalue (a density statement about the
  Hurwitz points on `SU(2)`); it is stated, not assumed anywhere below.
* **`norm_eigenval_prime_pow_le`**: under `RamanujanAtTwo n p`, `‖λ(p^k)‖ ≤ (k + 1) p^{k(n+1)/2}` (the Hecke recursion is
  a `Sym^k` of a pair on the circle of radius `p^{(n+1)/2}`).
* `charAvg n m`: the mean over the Hurwitz quaternions of norm `m` of the character of spin `n/2` at `x/√m`,
  `(1/#S(m)) ∑_{x ∈ S m} h_n(tr x, m)/m^{n/2}`. **`abs_charAvg_le`**: under `RamanujanAtTwo n p` (one prime),
  `|charAvg n (p^k)| ≤ invDim n · (k + 1)/p^{k/2}`; **`equidistribution_of_ramanujan`**: it tends to `0` as `k → ∞`.
* **Unconditional**: `equidistribution_six_three`, `equidistribution_eight_three`, `equidistribution_fourteen_three`
  (spins 3, 4, 7 along the powers of 3) and `equidistribution_of_invDim_eq_zero` (every power of every `m`).
  `charAvg_zero`: at spin 0 the mean is `1` for every `m ≥ 1`; the photon does not equidistribute away.

The instances: Part A's import brings grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzWalk

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Finset Filter Topology

/-! ## The gap -/

/-- **The gap of the walk** at spin `n/2` and norm `p`: Hecke's trivial bound is strict on every invariant eigenvector. -/
def WalkGap (n p : ℕ) : Prop :=
  ∀ a : Idx n, eigenval n a 1 = 1 → ‖eigenval n a p‖ < ((p : ℝ) + 1) * Real.sqrt p ^ n

theorem S_prime_nonempty {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (S p).Nonempty := by
  rw [← Finset.card_pos, card_S_prime' hp hp2]; omega

/-- **The gap fails exactly when every step acts by one scalar**: at an odd prime, `WalkGap n p` holds exactly when no
invariant eigenvector `w` has `ρU(x) w = c w` for one `c` and every `x ∈ S p`. -/
theorem walkGap_iff (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    WalkGap n p ↔ ∀ a : Idx n, eigenval n a 1 = 1 →
      ¬ ∃ c : ℂ, ∀ x ∈ S p, step n x (eigenbasis n a) = c • eigenbasis n a := by
  have hc : ((S p).card : ℝ) / 24 = (p : ℝ) + 1 := by rw [card_S_prime' hp hp2]; push_cast; ring
  refine forall₂_congr fun a _ => ⟨fun h ⟨c, hc'⟩ => ?_, fun h => ?_⟩
  · have := norm_eigenval_eq_of_smul n a p (S_prime_nonempty hp hp2) c hc'
    rw [hc] at this
    linarith
  · refine lt_of_le_of_ne (norm_eigenval_prime_le n a hp hp2) fun he =>
      h ⟨24 * eigenval n a p / (S p).card, ?_⟩
    exact smul_of_norm_eigenval_eq n a p (S_prime_nonempty hp hp2) (by rw [hc]; exact he)

theorem two_sqrt_lt {p : ℕ} (hp : 1 < p) : 2 * Real.sqrt p < (p : ℝ) + 1 := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have h1 : (1 : ℝ) < Real.sqrt p := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hp)
  nlinarith

/-- **Ramanujan gives the gap**: `2 p^{(n+1)/2} < (p + 1) p^{n/2}`. -/
theorem walkGap_of_ramanujan {n p : ℕ} (hp : p.Prime) (h : RamanujanAtTwo n p) : WalkGap n p := by
  intro a h1
  have hb := h a h1
  rw [rpow_eq_sqrt_pow, pow_succ] at hb
  have hs : 0 < Real.sqrt p ^ n := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)) n
  have := two_sqrt_lt hp.one_lt
  nlinarith

theorem walkGap_six_three : WalkGap 6 3 := walkGap_of_ramanujan Nat.prime_three ramanujanAtTwo_six_three
theorem walkGap_eight_three : WalkGap 8 3 := walkGap_of_ramanujan Nat.prime_three ramanujanAtTwo_eight_three
theorem walkGap_fourteen_three : WalkGap 14 3 :=
  walkGap_of_ramanujan Nat.prime_three ramanujanAtTwo_fourteen_three

theorem walkGap_of_invDim_eq_zero {n : ℕ} (h : invDim n = 0) {p : ℕ} (hp : p.Prime) : WalkGap n p :=
  walkGap_of_ramanujan hp (ramanujanAtTwo_of_invDim_eq_zero h p)

/-- **At spin 0 there is no gap**: the photon `p + 1` reaches the trivial bound. -/
theorem not_walkGap_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ WalkGap 0 p := by
  intro h
  obtain ⟨a⟩ : Nonempty (Idx 0) := ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
  have := h a (eigenval_zero_one a)
  rw [eigenval_zero_prime a hp hp2, show ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_zero, mul_one] at this
  exact lt_irrefl _ this

/-! ## The powers of `p` under Ramanujan -/

/-- A two-term recursion with characteristic roots `α, β` is `symSum α β`. -/
theorem eq_symSum (α β : ℂ) (f : ℕ → ℂ) (h0 : f 0 = 1) (h1 : f 1 = α + β)
    (h : ∀ k, f (k + 2) = (α + β) * f (k + 1) - α * β * f k) : ∀ k, f k = RH.RankinPower.symSum α β k := by
  have key : ∀ k, f k = RH.RankinPower.symSum α β k ∧ f (k + 1) = RH.RankinPower.symSum α β (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [h0]; simp [RH.RankinPower.symSum], ?_⟩
      rw [h1, RH.RankinPower.symSum_succ]; simp [RH.RankinPower.symSum]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [h, ih.1, ih.2, RH.RankinPower.symSum_succ α β (k + 1), RH.RankinPower.symSum_succ α β k]
      ring
  exact fun k => (key k).1

theorem norm_symSum_le (α β : ℂ) (R : ℝ) (hα : ‖α‖ = R) (hβ : ‖β‖ = R) (k : ℕ) :
    ‖RH.RankinPower.symSum α β k‖ ≤ (k + 1) * R ^ k := by
  unfold RH.RankinPower.symSum
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ range (k + 1), ‖α ^ i * β ^ (k - i)‖ = R ^ k := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_pow, norm_pow, hα, hβ, ← pow_add, Nat.add_sub_cancel' hi']
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; rfl

/-- **Under Ramanujan the powers stay on the circle**: `‖λ_a(p^k)‖ ≤ (k + 1) p^{k(n+1)/2}` for every invariant
eigenvector, at an odd prime. -/
theorem norm_eigenval_prime_pow_le {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) (a : Idx n)
    (h1 : eigenval n a 1 = 1) (k : ℕ) :
    ‖eigenval n a (p ^ k)‖ ≤ (k + 1) * (Real.sqrt p ^ (n + 1)) ^ k := by
  set R := Real.sqrt p ^ (n + 1)
  have hR : 0 < R := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)) _
  have hR2 : R ^ 2 = (p : ℝ) ^ (n + 1) := by
    simp only [R]; rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  set t := (eigenval n a p).re
  have ht : eigenval n a p = (t : ℂ) := (eigenval_ofReal_re n a p).symm
  have hsq : t ^ 2 ≤ 4 * R ^ 2 := by rw [hR2]; exact (norm_le_iff_sq n a p).mp (h a h1)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((t : ℂ) ^ 2 - 4 * ((R ^ 2 : ℝ) : ℂ))
  set α : ℂ := ((t : ℂ) + s) / 2
  set β : ℂ := ((t : ℂ) - s) / 2
  have hsum : α + β = t := by simp only [α, β]; ring
  have hprod : α * β = ((R ^ 2 : ℝ) : ℂ) := by simp only [α, β]; linear_combination (1 / 4 : ℂ) * hs
  have hroots := (roots_norm_iff t (R ^ 2) (by positivity)).mpr hsq
  have hsR : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR.le
  have hα : ‖α‖ = R := by
    rw [← hsR]; exact hroots α (by rw [← hsum, ← hprod]; ring)
  have hβ : ‖β‖ = R := by
    rw [← hsR]; exact hroots β (by rw [← hsum, ← hprod]; ring)
  have hrec := eq_symSum α β (fun k => eigenval n a (p ^ k)) (by simpa using h1) (by simpa [hsum] using ht)
    (fun k => by
      show eigenval n a (p ^ (k + 2)) =
        (α + β) * eigenval n a (p ^ (k + 1)) - α * β * eigenval n a (p ^ k)
      rw [eigenval_prime_pow n a hp hp2 k, hsum, ← ht, hprod, hR2]
      push_cast
      ring)
  rw [show eigenval n a (p ^ k) = RH.RankinPower.symSum α β k from hrec k]
  exact norm_symSum_le α β R hα hβ k

/-! ## The mean of a character over the Hurwitz points -/

/-- **The mean of the character of spin `n/2`** over the Hurwitz quaternions of norm `m`, evaluated at the unit
quaternions `x/√m`: `(1/#S(m)) ∑_{x ∈ S m} h_n(tr x, m)/m^{n/2}` (`h_n` homogeneous of degree `n` in `(tr, √N)`). -/
def charAvg (n m : ℕ) : ℝ :=
  (1 / ((S m).card : ℝ)) * ∑ x ∈ S m, (RH.LefschetzTau.symTrace n (htr x) m : ℝ) / Real.sqrt m ^ n

theorem charAvg_eq (n m : ℕ) : charAvg n m = (heckeTr n m : ℝ) / ((S m).card * Real.sqrt m ^ n) := by
  rw [charAvg, heckeTr, ← Finset.sum_div]; push_cast; field_simp

/-- **At spin 0 the mean is `1`** for every `m ≥ 1`: the photon. -/
theorem charAvg_zero {m : ℕ} (hm : 0 < m) : charAvg 0 m = 1 := by
  have h0 : ((S m).card : ℝ) ≠ 0 := by
    rw [card_S_eq_vendored m hm]
    have : 0 < Fo m := by
      unfold Fo
      exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1)
        ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.ne', odd_one⟩⟩
    positivity
  rw [charAvg_eq, heckeTr_zero, pow_zero, mul_one]; push_cast; exact div_self h0

theorem Fo_ge {m : ℕ} (hm : Odd m) : m ≤ Fo m := by
  unfold Fo
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors_self m hm0, hm⟩)

/-- **The rate**: under `RamanujanAtTwo n p` at one odd prime, `|charAvg n (p^k)| ≤ invDim n · (k + 1)/p^{k/2}`. -/
theorem abs_charAvg_le {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) (k : ℕ) :
    |charAvg n (p ^ k)| ≤ invDim n * ((k + 1) / Real.sqrt p ^ k) := by
  set r := Real.sqrt p
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hr2 : r ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have hpk : Real.sqrt ((p ^ k : ℕ) : ℝ) = r ^ k := by
    push_cast; rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, ← pow_two, hr2]
  -- the numerator
  have hnum : |(heckeTr n (p ^ k) : ℝ)| ≤ 24 * invDim n * ((k + 1) * (r ^ (n + 1)) ^ k) := by
    have h2 : ‖(heckeTr n (p ^ k) : ℂ)‖ ≤ 24 * ((univ.filter fun a : Idx n => eigenval n a 1 = 1).card *
        ((k + 1) * (r ^ (n + 1)) ^ k)) := by
      rw [heckeTr_eq_sum_invariant, norm_mul, show ‖(24 : ℂ)‖ = 24 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a ha =>
        norm_eigenval_prime_pow_le hp hp2 h a (Finset.mem_filter.mp ha).2 k
    rw [card_invariant] at h2
    have e : ‖(heckeTr n (p ^ k) : ℂ)‖ = |(heckeTr n (p ^ k) : ℝ)| := by
      rw [show ((heckeTr n (p ^ k) : ℤ) : ℂ) = (((heckeTr n (p ^ k) : ℤ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rw [e] at h2
    linarith
  -- the denominator
  have hcard : 24 * (r ^ k) ^ 2 ≤ ((S (p ^ k)).card : ℝ) := by
    rw [card_S_eq_vendored _ (pow_pos hp.pos k), ← pow_mul, mul_comm k 2, pow_mul, hr2]
    have := Fo_ge ((hp.odd_of_ne_two hp2).pow (n := k))
    push_cast
    have h' : ((p ^ k : ℕ) : ℝ) ≤ (Fo (p ^ k) : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hD : 0 < 24 * (r ^ k) ^ 2 * (r ^ k) ^ n := by positivity
  rw [charAvg_eq, hpk, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ ((S (p ^ k)).card : ℝ) * (r ^ k) ^ n by positivity)]
  calc |(heckeTr n (p ^ k) : ℝ)| / (((S (p ^ k)).card : ℝ) * (r ^ k) ^ n)
      ≤ |(heckeTr n (p ^ k) : ℝ)| / (24 * (r ^ k) ^ 2 * (r ^ k) ^ n) := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) hD
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 24 * invDim n * ((k + 1) * (r ^ (n + 1)) ^ k) / (24 * (r ^ k) ^ 2 * (r ^ k) ^ n) :=
        div_le_div_of_nonneg_right hnum hD.le
    _ = invDim n * ((k + 1) / r ^ k) := by
        have hrk : r ^ k ≠ 0 := by positivity
        rw [← pow_mul, mul_comm (n + 1) k, pow_mul, pow_succ]
        field_simp

/-- **Equidistribution of the Hurwitz points for the characters**: under `RamanujanAtTwo n p` at one odd prime, the
mean of the character of spin `n/2` over the Hurwitz quaternions of norm `p^k`, at `x/√(p^k)`, tends to `0`. -/
theorem equidistribution_of_ramanujan {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) :
    Tendsto (fun k => charAvg n (p ^ k)) atTop (𝓝 0) := by
  have hr : 1 < Real.sqrt p := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hp.one_lt)
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  have hlim : Tendsto (fun k : ℕ => (invDim n : ℝ) * (((k : ℝ) + 1) / Real.sqrt p ^ k)) atTop (𝓝 0) := by
    have := (h1.add h0).const_mul (invDim n : ℝ)
    simp only [pow_one, pow_zero, add_zero, mul_zero] at this
    refine this.congr fun k => ?_
    rw [add_div]
  refine squeeze_zero_norm (fun k => ?_) hlim
  rw [Real.norm_eq_abs]
  exact abs_charAvg_le hp hp2 h k

/-! ## Unconditional cases -/

/-- **Spin 3 equidistributes along the powers of 3**, with no hypothesis (`ramanujanAtTwo_six_three`). -/
theorem equidistribution_six_three : Tendsto (fun k => charAvg 6 (3 ^ k)) atTop (𝓝 0) :=
  equidistribution_of_ramanujan Nat.prime_three (by norm_num) ramanujanAtTwo_six_three

theorem equidistribution_eight_three : Tendsto (fun k => charAvg 8 (3 ^ k)) atTop (𝓝 0) :=
  equidistribution_of_ramanujan Nat.prime_three (by norm_num) ramanujanAtTwo_eight_three

theorem equidistribution_fourteen_three : Tendsto (fun k => charAvg 14 (3 ^ k)) atTop (𝓝 0) :=
  equidistribution_of_ramanujan Nat.prime_three (by norm_num) ramanujanAtTwo_fourteen_three

/-- When the units fix no form the character sums vanish identically (`heckeTr_eq_zero`): the mean is `0` at every
norm. -/
theorem charAvg_of_invDim_eq_zero {n : ℕ} (h : invDim n = 0) (m : ℕ) : charAvg n m = 0 := by
  rw [charAvg_eq, heckeTr_eq_zero ((invDim_eq_zero_iff n).mp h)]; simp

end RH.HurwitzWalk

#print axioms RH.HurwitzWalk.walkGap_iff
#print axioms RH.HurwitzWalk.walkGap_of_ramanujan
#print axioms RH.HurwitzWalk.walkGap_six_three
#print axioms RH.HurwitzWalk.walkGap_eight_three
#print axioms RH.HurwitzWalk.walkGap_fourteen_three
#print axioms RH.HurwitzWalk.walkGap_of_invDim_eq_zero
#print axioms RH.HurwitzWalk.not_walkGap_zero
#print axioms RH.HurwitzWalk.norm_eigenval_prime_pow_le
#print axioms RH.HurwitzWalk.charAvg_eq
#print axioms RH.HurwitzWalk.charAvg_zero
#print axioms RH.HurwitzWalk.abs_charAvg_le
#print axioms RH.HurwitzWalk.equidistribution_of_ramanujan
#print axioms RH.HurwitzWalk.equidistribution_six_three
#print axioms RH.HurwitzWalk.equidistribution_eight_three
#print axioms RH.HurwitzWalk.equidistribution_fourteen_three
#print axioms RH.HurwitzWalk.charAvg_of_invDim_eq_zero
