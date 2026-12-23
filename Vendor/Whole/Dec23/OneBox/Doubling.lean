import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The doubling criterion for boxes in four directions

`Z t a b c` is a positive function of four periods, unchanged when two periods are exchanged, and in the first period a sum
of powers `Z t a b c = ∑ λ_i ^ t` with `λ_i ≥ 0` for `t ≥ 2` (`Box Z`). The purity at the period `t` is
`Z (2t) a b c / Z t a b c ^ 2`; it is `1` when one `λ_i` is left.

* `Spectral.double`: a purity `≥ 1 - v` with `v ≤ 1/8` becomes `≥ 1 - (2/3) v²` when the period is doubled.
* `Box.scale`: from purity `≥ 1 - v`, `v ≤ 1/80`, on the box `M × (2M)³`, the purities `≥ 1 - (2/3)(2^j v)²` on the boxes
  `2M × (4M)^j × (2M)^(3-j)`, `j = 0, 1, 2, 3`.
* `Spectral.log_le`: `p log z(q) ≤ q log z(p)` for `2 ≤ p ≤ q`, which carries a bound between two scales.
* `Box.purity_cube`: purity `≥ 1 - u`, `u < 1/80`, on the one box `L₀ × (2L₀)³` gives, for every side `L ≥ 2L₀`, purity
  `≥ 1 - (1/80)(80u)^(n/L₀)` on `n × L³` at a period `n = 2^(k+1) L₀`.
* `exists_top`: purity `≥ 1 - u`, `u < 1/2`, at the period `n` leaves one `λ` with every other `λ_i ^ n ≤ u/(1-u) λ ^ n`.

Why it is here: with `Z` the partition function of the 4D Wilson lattice on a box, it turns one inequality on one box into
the gap at every larger side, which is `RH.TransferOperator.UniformGap`.
-/

set_option autoImplicit false

namespace RH.OneBox

open Filter Topology

/-- `z n = ∑ λ_i ^ n` for `n ≥ 2`, with `λ_i ≥ 0`. -/
def Spectral (z : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (lam : ι → ℝ), (∀ i, 0 ≤ lam i) ∧ ∀ n, 2 ≤ n → HasSum (fun i => lam i ^ n) (z n)

/-! ## Sums of powers -/

section sums

variable {ι : Type*} {y : ι → ℝ}

theorem finset_sq_le (hy : ∀ i, 0 ≤ y i) (S : Finset ι) : ∑ i ∈ S, y i ^ 2 ≤ (∑ i ∈ S, y i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [mul_nonneg (hy a) (Finset.sum_nonneg fun i (_ : i ∈ S) => hy i)]

theorem finset_four_le (hy : ∀ i, 0 ≤ y i) (S : Finset ι) :
    2 * ((∑ i ∈ S, y i ^ 2) ^ 2 - ∑ i ∈ S, y i ^ 4) ≤ ((∑ i ∈ S, y i) ^ 2 - ∑ i ∈ S, y i ^ 2) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := finset_sq_le hy S
    have h0 : 0 ≤ ∑ i ∈ S, y i := Finset.sum_nonneg fun i _ => hy i
    set s := ∑ i ∈ S, y i
    set q := ∑ i ∈ S, y i ^ 2
    set r := ∑ i ∈ S, y i ^ 4
    have e1 : 0 ≤ y a * s * (s ^ 2 - q) := mul_nonneg (mul_nonneg (hy a) h0) (sub_nonneg.2 h1)
    have e2 : 0 ≤ y a ^ 2 * (s ^ 2 - q) := mul_nonneg (sq_nonneg _) (sub_nonneg.2 h1)
    nlinarith

theorem hasSum_sq_le (hy : ∀ i, 0 ≤ y i) {A B : ℝ} (hA : HasSum y A) (hB : HasSum (fun i => y i ^ 2) B) : B ≤ A ^ 2 :=
  le_of_tendsto_of_tendsto' hB (hA.pow 2) fun S => finset_sq_le hy S

theorem hasSum_four_le (hy : ∀ i, 0 ≤ y i) {A B C : ℝ} (hA : HasSum y A) (hB : HasSum (fun i => y i ^ 2) B)
    (hC : HasSum (fun i => y i ^ 4) C) : 2 * (B ^ 2 - C) ≤ (A ^ 2 - B) ^ 2 :=
  le_of_tendsto_of_tendsto' (((hB.pow 2).sub hC).const_mul 2) (((hA.pow 2).sub hB).pow 2) fun S => finset_four_le hy S

/-- **One eigenvalue is left.** If `∑ λ_i ^ (2n) ≥ (1 - u) (∑ λ_i ^ n)²` with `u < 1/2`, there is one `i₀` with `λ_{i₀} > 0`
and `λ_i ^ n ≤ u/(1-u) λ_{i₀} ^ n` for every other `i`. -/
theorem exists_top {lam : ι → ℝ} (h0 : ∀ i, 0 ≤ lam i) {n : ℕ} (hn : n ≠ 0) {A B u : ℝ}
    (hA : HasSum (fun i => lam i ^ n) A) (hB : HasSum (fun i => lam i ^ (2 * n)) B) (hpos : 0 < A) (hu : u < 1 / 2)
    (hP : 1 - u ≤ B / A ^ 2) :
    ∃ i₀, 0 < lam i₀ ∧ ∀ i, i ≠ i₀ → lam i ^ n ≤ u / (1 - u) * lam i₀ ^ n := by
  classical
  have hB' : (1 - u) * A ^ 2 ≤ B := (le_div_iff₀ (by positivity)).1 hP
  -- some weight is at least `1 - u`
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (1 - u) * A ≤ lam i₀ ^ n := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ : ∃ j, 0 < lam j ^ n := by
      by_contra h
      push Not at h
      have : A ≤ 0 := hasSum_le h hA hasSum_zero
      linarith
    have hlt : B < (1 - u) * A * A := by
      refine hasSum_lt (i := j) (fun i => ?_) ?_ hB (hA.mul_left ((1 - u) * A))
      · show lam i ^ (2 * n) ≤ (1 - u) * A * lam i ^ n
        rw [two_mul, pow_add]
        exact mul_le_mul_of_nonneg_right (hcon i).le (pow_nonneg (h0 i) n)
      · show lam j ^ (2 * n) < (1 - u) * A * lam j ^ n
        rw [two_mul, pow_add]
        exact mul_lt_mul_of_pos_right (hcon j) hj
    nlinarith
  have hu1 : 0 < 1 - u := by linarith
  have hpow : 0 < lam i₀ ^ n := lt_of_lt_of_le (mul_pos hu1 hpos) hi₀
  refine ⟨i₀, lt_of_le_of_ne (h0 i₀) fun h => ?_, fun i hi => ?_⟩
  · rw [← h, zero_pow hn] at hpow
    exact lt_irrefl _ hpow
  · have h2 : lam i₀ ^ n + lam i ^ n ≤ A := by
      have h := sum_le_hasSum {i₀, i} (fun k _ => pow_nonneg (h0 k) n) hA
      rwa [Finset.sum_pair (Ne.symm hi)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hu1]
    nlinarith

end sums

/-! ## One direction -/

section one

variable {z : ℕ → ℝ}

theorem Spectral.sq_le (h : Spectral z) {n : ℕ} (hn : 2 ≤ n) : z (2 * n) ≤ z n ^ 2 := by
  obtain ⟨ι, lam, h0, hs⟩ := h
  refine hasSum_sq_le (fun i => pow_nonneg (h0 i) n) (hs n hn) ((hs (2 * n) (by omega)).congr_fun fun i => ?_)
  show (lam i ^ n) ^ 2 = lam i ^ (2 * n)
  rw [← pow_mul, mul_comm]

/-- **Doubling squares the defect.** -/
theorem Spectral.double (h : Spectral z) {n : ℕ} (hn : 2 ≤ n) (hz : 0 < z n) (hz2 : 0 < z (2 * n)) {v : ℝ} (hv : v ≤ 1 / 8)
    (hP : 1 - v ≤ z (2 * n) / z n ^ 2) :
    1 - 2 / 3 * v ^ 2 ≤ z (2 * (2 * n)) / z (2 * n) ^ 2 := by
  have h1 := h.sq_le hn
  obtain ⟨ι, lam, h0, hs⟩ := h
  have h4 := hasSum_four_le (fun i => pow_nonneg (h0 i) n) (hs n hn)
    ((hs (2 * n) (by omega)).congr_fun fun i => show (lam i ^ n) ^ 2 = lam i ^ (2 * n) by rw [← pow_mul, mul_comm])
    ((hs (2 * (2 * n)) (by omega)).congr_fun fun i =>
      show (lam i ^ n) ^ 4 = lam i ^ (2 * (2 * n)) by rw [← pow_mul]; congr 1; ring)
  rw [le_div_iff₀ (by positivity)] at hP ⊢
  set A := z n ^ 2
  set B := z (2 * n)
  have hA : 0 < A := by positivity
  -- `A - B ≤ v A` and `(1 - v) A ≤ B`
  have e1 : (A - B) ^ 2 ≤ (v * A) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e2 : (7 / 8 * A) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have e3 : v ^ 2 * (7 / 8 * A) ^ 2 ≤ v ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left e2 (sq_nonneg v)
  nlinarith

/-- `z(q)^p ≤ z(p)^q` for `2 ≤ p ≤ q`, in logarithms. -/
theorem Spectral.log_le (h : Spectral z) (hz : ∀ n, 0 < z n) {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    p * Real.log (z q) ≤ q * Real.log (z p) := by
  obtain ⟨ι, lam, h0, hs⟩ := h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set Λ := Real.exp (Real.log (z p) / p) with hΛ
  have hΛp : Λ ^ p = z p := by
    rw [hΛ, ← Real.exp_nat_mul, mul_div_cancel₀ _ hp0.ne', Real.exp_log (hz p)]
  have hle : ∀ i, lam i ≤ Λ := fun i => by
    refine le_of_pow_le_pow_left₀ (n := p) (by omega) (Real.exp_pos _).le ?_
    rw [hΛp]
    exact le_hasSum (hs p hp) i fun j _ => pow_nonneg (h0 j) p
  have h1 : z q ≤ z p * Λ ^ (q - p) := by
    refine hasSum_le (fun i => ?_) (hs q (hp.trans hpq)) ((hs p hp).mul_right (Λ ^ (q - p)))
    show lam i ^ q ≤ lam i ^ p * Λ ^ (q - p)
    rw [← Nat.add_sub_cancel' hpq, pow_add, Nat.add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) (hle i) _) (pow_nonneg (h0 i) p)
  rw [← hΛp, ← pow_add, Nat.add_sub_cancel' hpq] at h1
  have h2 := Real.log_le_log (hz q) h1
  rw [Real.log_pow, hΛ, Real.log_exp] at h2
  calc p * Real.log (z q) ≤ p * (q * (Real.log (z p) / p)) := mul_le_mul_of_nonneg_left h2 hp0.le
    _ = q * Real.log (z p) := by field_simp

end one

/-! ## Four directions -/

/-- A positive function of four periods, unchanged when two of them are exchanged, which is a sum of powers in each. -/
structure Box (Z : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  pos : ∀ t a b c, 0 < Z t a b c
  spec : ∀ a b c, Spectral fun t => Z t a b c
  swap₁ : ∀ t a b c, Z t a b c = Z a t b c
  swap₂ : ∀ t a b c, Z t a b c = Z t b a c
  swap₃ : ∀ t a b c, Z t a b c = Z t a c b

/-- The bound carried from one direction to another. `A`, `T`, `W`, `V` are the values at a box, with the period doubled in
one direction, in the other, and in both. -/
theorem cross {A T W V v : ℝ} (hA : 0 < A) (hT : 0 < T) (hW : 0 < W) (hWA : W ≤ A ^ 2) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 8) (h1 : 1 - v ≤ T / A ^ 2) (h2 : 1 - 2 / 3 * v ^ 2 ≤ V / T ^ 2) : 1 - 2 * v ≤ V / W ^ 2 := by
  rw [le_div_iff₀ (by positivity)] at h1 h2 ⊢
  have hW2 : W ^ 2 ≤ (A ^ 2) ^ 2 := pow_le_pow_left₀ hW.le hWA 2
  have hT2 : ((1 - v) * A ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (sq_nonneg A)) h1 2
  have hc : 0 ≤ 1 - 2 / 3 * v ^ 2 := by nlinarith
  have h3 : (1 - 2 / 3 * v ^ 2) * ((1 - v) * A ^ 2) ^ 2 ≤ V := (mul_le_mul_of_nonneg_left hT2 hc).trans h2
  have h4 : 1 - 2 * v ≤ (1 - 2 / 3 * v ^ 2) * (1 - v) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg v) hv0, sq_nonneg (v ^ 2), sq_nonneg v]
  calc (1 - 2 * v) * W ^ 2 ≤ (1 - 2 * v) * (A ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hW2 (by linarith)
    _ ≤ (1 - 2 / 3 * v ^ 2) * (1 - v) ^ 2 * (A ^ 2) ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = (1 - 2 / 3 * v ^ 2) * ((1 - v) * A ^ 2) ^ 2 := by ring
    _ ≤ V := h3

namespace Box

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- One more side doubled: the purity in the first direction on `M × (2M) × b × c` and `2M × (2M) × b × c` gives it on
`M × (4M) × b × c`. -/
theorem side (h : Box Z) {M b c : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 8)
    (h1 : 1 - v ≤ Z (2 * M) (2 * M) b c / Z M (2 * M) b c ^ 2) :
    1 - 2 * v ≤ Z (2 * M) (2 * (2 * M)) b c / Z M (2 * (2 * M)) b c ^ 2 := by
  have h2 := (h.spec (2 * M) b c).double hM (h.pos _ _ _ _) (h.pos _ _ _ _) hv h1
  refine cross (h.pos M (2 * M) b c) (h.pos (2 * M) (2 * M) b c) (h.pos _ _ _ _) ?_ hv0 hv h1 ?_
  · have := (h.spec M b c).sq_le (n := 2 * M) (by omega)
    rwa [h.swap₁ (2 * (2 * M)) M, h.swap₁ (2 * M) M] at this
  · rw [h.swap₁ (2 * M) (2 * (2 * M))]
    exact h2

/-- **One scale.** -/
theorem scale (h : Box Z) {M : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 80)
    (h0 : 1 - v ≤ Z (2 * M) (2 * M) (2 * M) (2 * M) / Z M (2 * M) (2 * M) (2 * M) ^ 2) :
    1 - 2 / 3 * v ^ 2 ≤ Z (2 * (2 * M)) (2 * M) (2 * M) (2 * M) / Z (2 * M) (2 * M) (2 * M) (2 * M) ^ 2 ∧
    1 - 2 / 3 * (2 * v) ^ 2 ≤
      Z (2 * (2 * M)) (2 * (2 * M)) (2 * M) (2 * M) / Z (2 * M) (2 * (2 * M)) (2 * M) (2 * M) ^ 2 ∧
    1 - 2 / 3 * (4 * v) ^ 2 ≤
      Z (2 * (2 * M)) (2 * (2 * M)) (2 * (2 * M)) (2 * M) / Z (2 * M) (2 * (2 * M)) (2 * (2 * M)) (2 * M) ^ 2 ∧
    1 - 2 / 3 * (8 * v) ^ 2 ≤
      Z (2 * (2 * M)) (2 * (2 * M)) (2 * (2 * M)) (2 * (2 * M)) /
        Z (2 * M) (2 * (2 * M)) (2 * (2 * M)) (2 * (2 * M)) ^ 2 := by
  have s1 := h.side hM hv0 (by linarith) h0
  rw [h.swap₂ (2 * M) (2 * (2 * M)), h.swap₂ M (2 * (2 * M))] at s1
  have s2 := h.side hM (v := 2 * v) (by linarith) (by linarith) s1
  rw [h.swap₂ (2 * M) (2 * (2 * M)), h.swap₂ M (2 * (2 * M)), h.swap₃ (2 * M), h.swap₃ M,
    h.swap₂ (2 * M) (2 * (2 * M)), h.swap₂ M (2 * (2 * M))] at s2
  have s3 := h.side hM (v := 2 * (2 * v)) (by linarith) (by linarith) s2
  have d0 := (h.spec _ _ _).double hM (h.pos _ _ _ _) (h.pos _ _ _ _) (by linarith) h0
  have d1 := (h.spec _ _ _).double hM (h.pos _ _ _ _) (h.pos _ _ _ _) (by linarith) s1
  have d2 := (h.spec _ _ _).double hM (h.pos _ _ _ _) (h.pos _ _ _ _) (by linarith) s2
  have d3 := (h.spec _ _ _).double hM (h.pos _ _ _ _) (h.pos _ _ _ _) (by linarith) s3
  refine ⟨d0, ?_, ?_, ?_⟩
  · rwa [h.swap₂ _ (2 * M) (2 * (2 * M)), h.swap₂ (2 * M) (2 * M) (2 * (2 * M))] at d1
  · rw [h.swap₂ _ (2 * M) (2 * (2 * M)), h.swap₂ (2 * M) (2 * M) (2 * (2 * M)), h.swap₃ _ _ (2 * M),
      h.swap₃ (2 * M) _ (2 * M)] at d2
    calc _ = 1 - 2 / 3 * (2 * (2 * v)) ^ 2 := by ring
      _ ≤ _ := d2
  · calc _ = 1 - 2 / 3 * (2 * (2 * (2 * v))) ^ 2 := by ring
      _ ≤ _ := d3

/-- Two steps of the chain `b ≥ (1 - x) a`, `c ≥ (1 - y) b²`. -/
theorem _root_.RH.OneBox.chain {a b c x y : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx : x ≤ 1) (hy0 : 0 ≤ y)
    (hy : y ≤ 1) (h1 : (1 - x) * a ≤ b) (h2 : 1 - y ≤ c / b ^ 2) (hb : 0 < b) : (1 - (y + 2 * x)) * a ^ 2 ≤ c := by
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : ((1 - x) * a) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) ha.le) h1 2
  have h4 : 1 - (y + 2 * x) ≤ (1 - y) * (1 - x) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy) (sq_nonneg x), mul_nonneg hx0 hy0]
  calc (1 - (y + 2 * x)) * a ^ 2 ≤ (1 - y) * (1 - x) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg a)
    _ = (1 - y) * ((1 - x) * a) ^ 2 := by ring
    _ ≤ (1 - y) * b ^ 2 := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ ≤ c := h2

/-- **All four periods doubled**: `Z(4M, 4M, 4M, 4M) ≥ (1 - 80 v²) Z(2M, 2M, 2M, 2M)^16`. -/
theorem whole (h : Box Z) {M : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 80)
    (h0 : 1 - v ≤ Z (2 * M) (2 * M) (2 * M) (2 * M) / Z M (2 * M) (2 * M) (2 * M) ^ 2) :
    (1 - 80 * v ^ 2) * Z (2 * M) (2 * M) (2 * M) (2 * M) ^ 16 ≤
      Z (2 * (2 * M)) (2 * (2 * M)) (2 * (2 * M)) (2 * (2 * M)) := by
  obtain ⟨d0, d1, d2, d3⟩ := h.scale hM hv0 hv h0
  have hv2 : v ^ 2 ≤ 1 / 6400 := by nlinarith
  have hv2' : 0 ≤ v ^ 2 := sq_nonneg v
  have hpos := h.pos (2 * M) (2 * M) (2 * M) (2 * M)
  set a := Z (2 * M) (2 * M) (2 * M) (2 * M) with ha
  have e0 : (1 - 2 / 3 * v ^ 2) * a ^ 2 ≤ Z (2 * M) (2 * (2 * M)) (2 * M) (2 * M) := by
    rw [h.swap₁ (2 * M) (2 * (2 * M))]
    exact (le_div_iff₀ (by positivity)).1 d0
  have e1 := chain (by positivity) (by positivity) (by nlinarith) (by positivity) (by nlinarith) e0 d1 (h.pos _ _ _ _)
  rw [h.swap₁ (2 * (2 * M)) (2 * (2 * M)) (2 * M), h.swap₃ (2 * (2 * M)) (2 * (2 * M)) (2 * M),
    h.swap₂ (2 * (2 * M)) (2 * (2 * M)) (2 * M), h.swap₁ (2 * (2 * M)) (2 * M) (2 * (2 * M))] at e1
  have e2 := chain (by positivity) (by positivity) (by nlinarith) (by positivity) (by nlinarith) e1 d2 (h.pos _ _ _ _)
  rw [h.swap₃ (2 * (2 * M)) (2 * (2 * M)) (2 * (2 * M)), h.swap₂ (2 * (2 * M)) (2 * (2 * M)) (2 * M),
    h.swap₁ (2 * (2 * M)) (2 * M)] at e2
  have e3 := chain (by positivity) (by positivity) (by nlinarith) (by positivity) (by nlinarith) e2 d3 (h.pos _ _ _ _)
  calc _ = (1 - (2 / 3 * (8 * v) ^ 2 + 2 * (2 / 3 * (4 * v) ^ 2 + 2 * (2 / 3 * (2 * v) ^ 2 + 2 * (2 / 3 * v ^ 2))))) *
        (((a ^ 2) ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ _ := e3

/-- Three sides changed one at a time: `log Z(n, q, q, q) / q³ ≤ log Z(n, p, p, p) / p³` for `2 ≤ p ≤ q`. -/
theorem log_cube_le (h : Box Z) (n : ℕ) {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    (p : ℝ) ^ 3 * Real.log (Z n q q q) ≤ (q : ℝ) ^ 3 * Real.log (Z n p p p) := by
  have key : ∀ b c, (p : ℝ) * Real.log (Z n q b c) ≤ q * Real.log (Z n p b c) := fun b c => by
    rw [h.swap₁ n q, h.swap₁ n p]
    exact (h.spec n b c).log_le (fun _ => h.pos _ _ _ _) hp hpq
  have k1 := key q q
  have k2 := key p q
  rw [h.swap₂ n q p q] at k2
  have k3 := key p p
  rw [h.swap₂ n q p p, h.swap₃ n p q p] at k3
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc (p : ℝ) ^ 3 * Real.log (Z n q q q) = (p : ℝ) ^ 2 * (p * Real.log (Z n q q q)) := by ring
    _ ≤ (p : ℝ) ^ 2 * (q * Real.log (Z n p q q)) := mul_le_mul_of_nonneg_left k1 (by positivity)
    _ = (p : ℝ) * q * (p * Real.log (Z n p q q)) := by ring
    _ ≤ (p : ℝ) * q * (q * Real.log (Z n p p q)) := mul_le_mul_of_nonneg_left k2 (by positivity)
    _ = (q : ℝ) ^ 2 * (p * Real.log (Z n p p q)) := by ring
    _ ≤ (q : ℝ) ^ 2 * (q * Real.log (Z n p p p)) := mul_le_mul_of_nonneg_left k3 (by positivity)
    _ = _ := by ring

/-- **Between two scales.** On `n × L³` with `m ≤ L ≤ 2m` the purity is at least `w`, when `w ≤ 1` and
`w Z(n, m, m, m)^16 ≤ Z(2n, 2m, 2m, 2m)`. -/
theorem between (h : Box Z) (n : ℕ) {m L : ℕ} (hm : 2 ≤ m) (h1 : m ≤ L) (h2 : L ≤ 2 * m) {w : ℝ} (hw0 : 0 < w)
    (hw1 : w ≤ 1) (hw : w * Z n m m m ^ 16 ≤ Z (2 * n) (2 * m) (2 * m) (2 * m)) :
    w ≤ Z (2 * n) L L L / Z n L L L ^ 2 := by
  have a1 := h.log_cube_le n hm h1
  have a2 := h.log_cube_le (2 * n) (hm.trans h1) h2
  have a3 := Real.log_le_log (mul_pos hw0 (pow_pos (h.pos _ _ _ _) 16)) hw
  rw [Real.log_mul hw0.ne' (pow_pos (h.pos _ _ _ _) 16).ne', Real.log_pow] at a3
  have a4 : Real.log w ≤ 0 := Real.log_nonpos hw0.le hw1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (L : ℝ) ^ 3 ≤ 8 * (m : ℝ) ^ 3 := by
    have : (L : ℝ) ≤ 2 * m := by exact_mod_cast h2
    calc (L : ℝ) ^ 3 ≤ (2 * m) ^ 3 := pow_le_pow_left₀ hL0.le this 3
      _ = _ := by ring
  push_cast at a2 a3
  have hP : 0 < Z (2 * n) L L L / Z n L L L ^ 2 := div_pos (h.pos _ _ _ _) (pow_pos (h.pos _ _ _ _) 2)
  rw [← Real.log_le_log_iff hw0 hP, Real.log_div (h.pos _ _ _ _).ne' (pow_pos (h.pos _ _ _ _) 2).ne', Real.log_pow]
  push_cast
  have hm3 : (0 : ℝ) < 8 * (m : ℝ) ^ 3 := by positivity
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  refine le_of_mul_le_mul_left ?_ hm3
  -- `8m³ log w ≤ L³ log w ≤ L³ (Y - 16 X) ≤ 8m³ (q - 2p)`
  have b1 : 8 * (m : ℝ) ^ 3 * Real.log w ≤ (L : ℝ) ^ 3 * Real.log w := mul_le_mul_of_nonpos_right hL2 a4
  have b2 := mul_le_mul_of_nonneg_left a3 hL3.le
  nlinarith

/-- The purities at the scales `2^k L₀`. -/
theorem scales (h : Box Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80)
    (h0 : 1 - u ≤ Z (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2) (k : ℕ) :
    1 - 1 / 80 * (80 * u) ^ 2 ^ k ≤
      Z (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) /
        Z (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) ^ 2 := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    linarith
  | succ k ih =>
    have hM : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hx0 : 0 ≤ (80 * u) ^ 2 ^ k := by positivity
    have hx1 : (80 * u) ^ 2 ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h3 := (h.scale hM (by positivity) (by linarith) ih).2.2.2
    have e : 2 ^ (k + 1) * L₀ = 2 * (2 ^ k * L₀) := by ring
    have e' : (80 * u) ^ 2 ^ (k + 1) = ((80 * u) ^ 2 ^ k) ^ 2 := by rw [← pow_mul, pow_succ]
    rw [e, e']
    refine le_trans ?_ h3
    nlinarith [sq_nonneg ((80 * u) ^ 2 ^ k)]

/-- **One box gives the purity at every larger side.** If the purity on `L₀ × (2L₀)³` is at least `1 - u` with `u ≤ 1/80`,
then for every `L ≥ 2L₀` there is a period `n = 2^(k+1) L₀` with purity at least `1 - (1/80)(80u)^(2^(k+1))` on `n × L³`. -/
theorem purity_cube (h : Box Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80)
    (h0 : 1 - u ≤ Z (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2) {L : ℕ}
    (hL : 2 * L₀ ≤ L) :
    ∃ k : ℕ, 1 - 1 / 80 * (80 * u) ^ 2 ^ (k + 1) ≤
      Z (2 * (2 ^ (k + 1) * L₀)) L L L / Z (2 ^ (k + 1) * L₀) L L L ^ 2 := by
  have hq : L / (2 * L₀) ≠ 0 := (Nat.div_pos hL (by omega)).ne'
  refine ⟨Nat.log 2 (L / (2 * L₀)), ?_⟩
  set k := Nat.log 2 (L / (2 * L₀)) with hk
  have l1 : 2 ^ k * (2 * L₀) ≤ L := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hq)
  have l2 : L < 2 ^ (k + 1) * (2 * L₀) :=
    (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hM : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hx0 : 0 ≤ (80 * u) ^ 2 ^ k := by positivity
  have hx1 : (80 * u) ^ 2 ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hw := h.whole hM (by positivity) (by linarith) (h.scales hL₀ hu0 hu h0 k)
  have e : 2 ^ (k + 1) * L₀ = 2 * (2 ^ k * L₀) := by ring
  have e' : 1 - 1 / 80 * (80 * u) ^ 2 ^ (k + 1) = 1 - 80 * (1 / 80 * (80 * u) ^ 2 ^ k) ^ 2 := by
    rw [pow_succ 2 k, pow_mul]; ring
  rw [e, e']
  refine h.between (2 * (2 ^ k * L₀)) (by omega) (by linarith) ?_ ?_ ?_ hw
  · have : 2 ^ (k + 1) * (2 * L₀) = 2 * (2 * (2 ^ k * L₀)) := by ring
    omega
  · nlinarith
  · nlinarith [sq_nonneg ((80 * u) ^ 2 ^ k)]

end Box

end RH.OneBox
