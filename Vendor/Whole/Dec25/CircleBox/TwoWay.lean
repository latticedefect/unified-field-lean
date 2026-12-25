import Vendor.Whole.Dec23.OneBox.Doubling

/-!
# One box in two unlike directions

`Z t N` is a positive function of a time `t` and a size `N`. In the time it is a sum of powers `∑ λ_i ^ t` with `λ_i ≥ 0`
(the trace of a power of a positive operator); in the size it is a sum of powers `∑ a_i ^ N` with real `a_i` of any sign (the trace
of a power of a symmetric operator). `TwoWay Z`. No symmetry between the two directions is asked: this is what differs from
`RH.OneBox.Box`, whose four periods can be exchanged.

* `boxTwo Z t N = 1 - Z (2t) (2N) / Z t N ^ 4`: the defect of one box, both directions doubled.
* `TwoWay.step`: a defect `≤ w ≤ 1/20` on `t × N`, `N` even, becomes `≤ 5 w²` on `2t × 2N`.
* `TwoWay.purity`: a defect `≤ u ≤ 1/20` on one box gives, for **every** size `L ≥ N`, even or odd, a time `2^k t` at which the
  purity in time is at least `1 - (3/5)(5u)^(2^k)`.
* `ratio_of_purity`: one purity `≥ 1 - c x^n`, `c (1 + x^n) ≤ 1`, at one time `n` leaves one eigenvalue with every other at most `x` times it.
* `TwoWay.ratio`: so one box with defect `u < 1/20` gives the ratio `(5u)^(1/t)` at every size `L ≥ N`.
* `space_defect_blind`: `Z t N = 2^N` has `Z t (2N) = Z t N ^ 2` for all `t`, `N` and no gap in time: the defect in the size alone,
  `1 - Z(2N)/Z(N)²`, says nothing about the gap.

Used by name, from `Vendor/Whole/Dec23/OneBox/Doubling.lean`: `Spectral`, `Spectral.double`, `Spectral.sq_le`, `Spectral.log_le`,
`exists_top`. New: the doubling without exchange of directions, the signed direction, the odd sizes.
-/

set_option autoImplicit false

namespace RH.GravityLaw.CircleBox

open RH.OneBox

/-- `Spectral.log_le` with positivity asked only where `Spectral` speaks. -/
theorem log_le' {z : ℕ → ℝ} (h : Spectral z) (hz : ∀ n, 2 ≤ n → 0 < z n) {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    p * Real.log (z q) ≤ q * Real.log (z p) := by
  have h' : Spectral fun n => if 2 ≤ n then z n else 1 := by
    obtain ⟨ι, lam, h0, hs⟩ := h
    exact ⟨ι, lam, h0, fun n hn => by simpa [hn] using hs n hn⟩
  have := h'.log_le (fun n => by
    by_cases hn : 2 ≤ n
    · simpa [hn] using hz n hn
    · simp [hn]) hp hpq
  simpa [hp, hp.trans hpq] using this

/-- A positive function of a time and a size, a sum of powers of nonnegative numbers in the time and of real numbers in the size. -/
structure TwoWay (Z : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ t N, 2 ≤ t → 2 ≤ N → 0 < Z t N
  time : ∀ N, 2 ≤ N → Spectral fun t => Z t N
  space : ∀ t, 2 ≤ t → ∃ (ι : Type) (a : ι → ℝ), ∀ N, 2 ≤ N → HasSum (fun i => a i ^ N) (Z t N)

/-- The defect of one box, both directions doubled. -/
noncomputable def boxTwo (Z : ℕ → ℕ → ℝ) (t N : ℕ) : ℝ := 1 - Z (2 * t) (2 * N) / Z t N ^ 4

/-- **One purity leaves one eigenvalue.** -/
theorem ratio_of_purity {ι : Type*} {lam : ι → ℝ} (h0 : ∀ i, 0 ≤ lam i) {n : ℕ} (hn : n ≠ 0) {A B c x : ℝ}
    (hA : HasSum (fun i => lam i ^ n) A) (hB : HasSum (fun i => lam i ^ (2 * n)) B) (hpos : 0 < A) (hx0 : 0 < x) (hx1 : x < 1)
    (hc : c * (1 + x ^ n) ≤ 1) (hP : 1 - c * x ^ n ≤ B / A ^ 2) :
    ∃ i₀, 0 < lam i₀ ∧ ∀ i, i ≠ i₀ → lam i ≤ x * lam i₀ := by
  have hy0 : 0 < x ^ n := pow_pos hx0 n
  have hy1 : x ^ n < 1 := pow_lt_one₀ hx0.le hx1 hn
  have hm := mul_le_mul_of_nonneg_right hc hy0.le
  have hcy : c * x ^ n < 1 / 2 := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨i₀, h1, h2⟩ := exists_top h0 hn hA hB hpos hcy hP
  refine ⟨i₀, h1, fun i hi => le_of_pow_le_pow_left₀ hn (mul_nonneg hx0.le h1.le) ?_⟩
  rw [mul_pow]
  refine (h2 i hi).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1.le n))
  rw [div_le_iff₀ (by linarith)]
  linarith

namespace TwoWay

variable {Z : ℕ → ℕ → ℝ}

/-- The sum of the powers of the absolute values: equal to `Z t` at even sizes and at least `Z t` at all sizes. -/
theorem exists_abs (h : TwoWay Z) {t : ℕ} (ht : 2 ≤ t) : ∃ s : ℕ → ℝ, Spectral s ∧ (∀ N, 2 ≤ N → Z t N ≤ s N) ∧
    (∀ N, 2 ≤ N → Even N → s N = Z t N) ∧ ∀ m L, 2 ≤ m → m ≤ L → ∀ w : ℝ, 0 ≤ w → w < 1 / 2 →
      1 - w ≤ s (2 * m) / s m ^ 2 → (1 - 2 * w) * s L ≤ Z t L := by
  obtain ⟨ι, a, ha⟩ := h.space t ht
  have hs : ∀ N, 2 ≤ N → HasSum (fun i => |a i| ^ N) (∑' i, |a i| ^ N) := fun N hN =>
    ((ha N hN).summable.abs.congr fun i => abs_pow _ _).hasSum
  have hle : ∀ N, 2 ≤ N → Z t N ≤ ∑' i, |a i| ^ N := fun N hN =>
    hasSum_le (fun i => (le_abs_self _).trans (abs_pow _ _).le) (ha N hN) (hs N hN)
  refine ⟨fun N => ∑' i, |a i| ^ N, ⟨ι, fun i => |a i|, fun i => abs_nonneg _, hs⟩, hle, fun N hN he => ?_, ?_⟩
  · exact (hs N hN).unique ((ha N hN).congr_fun fun i => he.pow_abs _)
  · intro m L hm hmL w hw0 hw hP
    have hAp : 0 < ∑' i, |a i| ^ m := (h.pos t m ht hm).trans_le (hle m hm)
    obtain ⟨i₀, h1, h2⟩ := exists_top (fun i => abs_nonneg (a i)) (by omega) (hs m hm) (hs (2 * m) (by omega)) hAp hw hP
    set A := ∑' i, |a i| ^ m
    set B := ∑' i, |a i| ^ (2 * m)
    set S := ∑' i, |a i| ^ L
    have hmax : ∀ i, |a i| ^ m ≤ |a i₀| ^ m := fun i => by
      by_cases hi : i = i₀
      · rw [hi]
      · refine (h2 i hi).trans (mul_le_of_le_one_left (by positivity) ?_)
        rw [div_le_one (by linarith)]; linarith
    have hB : B ≤ |a i₀| ^ m * A := by
      refine hasSum_le (fun i => ?_) (hs (2 * m) (by omega)) ((hs m hm).mul_left _)
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right (hmax i) (by positivity)
    have h3 : (1 - w) * A ≤ |a i₀| ^ m := by
      have := (le_div_iff₀ (by positivity)).1 hP
      refine le_of_mul_le_mul_right ?_ hAp
      calc (1 - w) * A * A = (1 - w) * A ^ 2 := by ring
        _ ≤ _ := this.trans hB
    have hS : S ≤ A * |a i₀| ^ (L - m) := by
      refine hasSum_le (fun i => ?_) (hs L (hm.trans hmL)) ((hs m hm).mul_right _)
      show |a i| ^ L ≤ |a i| ^ m * _
      rw [← Nat.add_sub_cancel' hmL, pow_add, Nat.add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le_of_pow_le_pow_left₀ (by omega) (abs_nonneg _) (hmax i)) _)
        (by positivity)
    have h4 : (1 - w) * S ≤ |a i₀| ^ L := by
      calc (1 - w) * S ≤ (1 - w) * (A * |a i₀| ^ (L - m)) := mul_le_mul_of_nonneg_left hS (by linarith)
        _ = (1 - w) * A * |a i₀| ^ (L - m) := by ring
        _ ≤ |a i₀| ^ m * |a i₀| ^ (L - m) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hmL]
    -- `|Z| ≥ |a₀|^L - (S - |a₀|^L)`, and `Z > 0`
    have h5 : |a i₀| ^ L + |a i₀| ^ L ≤ S + Z t L := by
      by_cases hsg : 0 ≤ a i₀ ^ L
      · have h6 := (hs L (hm.trans hmL)).add (ha L (hm.trans hmL))
        have h7 := le_hasSum h6 i₀ fun j _ => by
          have := neg_abs_le (a j ^ L)
          rw [abs_pow] at this
          linarith
        have h8 : a i₀ ^ L = |a i₀| ^ L := by rw [← abs_pow, abs_of_nonneg hsg]
        have h7' := h7
        beta_reduce at h7'
        linarith
      · have h6 := (hs L (hm.trans hmL)).sub (ha L (hm.trans hmL))
        have h7 := le_hasSum h6 i₀ fun j _ => by
          have := le_abs_self (a j ^ L)
          rw [abs_pow] at this
          linarith
        have h8 : -(a i₀ ^ L) = |a i₀| ^ L := by rw [← abs_pow, abs_of_neg (not_le.1 hsg)]
        have h9 := h.pos t L ht (hm.trans hmL)
        have h7' := h7
        beta_reduce at h7'
        linarith
    show (1 - 2 * w) * S ≤ Z t L
    linarith

/-- Doubling the size at an even size. -/
theorem space_double (h : TwoWay Z) {t N : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N) (he : Even N) {v : ℝ} (hv : v ≤ 1 / 8)
    (hP : 1 - v ≤ Z t (2 * N) / Z t N ^ 2) : 1 - 2 / 3 * v ^ 2 ≤ Z t (2 * (2 * N)) / Z t (2 * N) ^ 2 := by
  obtain ⟨s, hs, -, h1, -⟩ := h.exists_abs ht
  rw [← h1 N hN he, ← h1 (2 * N) (by omega) (even_two_mul _)] at hP
  rw [← h1 (2 * N) (by omega) (even_two_mul _), ← h1 (2 * (2 * N)) (by omega) (even_two_mul _)]
  refine hs.double hN ?_ ?_ hv hP
  · rw [h1 N hN he]; exact h.pos t N ht hN
  · rw [h1 (2 * N) (by omega) (even_two_mul _)]; exact h.pos t _ ht (by omega)

theorem space_sq_le (h : TwoWay Z) {t N : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N) (he : Even N) : Z t (2 * N) ≤ Z t N ^ 2 := by
  obtain ⟨s, hs, -, h1, -⟩ := h.exists_abs ht
  rw [← h1 N hN he, ← h1 (2 * N) (by omega) (even_two_mul _)]
  exact hs.sq_le hN

/-- The numbers of one step. `A, T, B, V` are the values on `t × N`, `2t × N`, `t × 2N`, `2t × 2N`; `Q` on `t × 4N`, `b` on
`2t × 4N`. -/
theorem mixed {B V Q b w : ℝ} (hQ : 0 < Q) (hB : 0 < B) (hw0 : 0 ≤ w) (hw : w ≤ 1 / 20) (h1 : (1 - w) * B ^ 2 ≤ V)
    (h2 : (1 - 2 / 3 * w ^ 2) * V ^ 2 ≤ b) (h3 : Q ≤ B ^ 2) : 1 - 21 / 10 * w ≤ b / Q ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e1 : ((1 - w) * B ^ 2) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (sq_nonneg B)) h1 2
  have e2 : Q ^ 2 ≤ (B ^ 2) ^ 2 := pow_le_pow_left₀ hQ.le h3 2
  have e3 : 1 - 21 / 10 * w ≤ (1 - 2 / 3 * w ^ 2) * (1 - w) ^ 2 := by
    nlinarith [mul_nonneg hw0 hw0, mul_nonneg hw0 (sub_nonneg.2 hw), mul_nonneg (mul_nonneg hw0 hw0) hw0,
      sq_nonneg (w ^ 2), mul_nonneg (mul_nonneg hw0 hw0) (sub_nonneg.2 hw)]
  calc (1 - 21 / 10 * w) * Q ^ 2 ≤ (1 - 21 / 10 * w) * (B ^ 2) ^ 2 := mul_le_mul_of_nonneg_left e2 (by linarith)
    _ ≤ (1 - 2 / 3 * w ^ 2) * (1 - w) ^ 2 * (B ^ 2) ^ 2 := mul_le_mul_of_nonneg_right e3 (by positivity)
    _ = (1 - 2 / 3 * w ^ 2) * ((1 - w) * B ^ 2) ^ 2 := by ring
    _ ≤ (1 - 2 / 3 * w ^ 2) * V ^ 2 := mul_le_mul_of_nonneg_left e1 (by nlinarith)
    _ ≤ b := h2

/-- The two purities inside the box: in the size at the doubled time, in the time at the doubled size. -/
theorem parts (h : TwoWay Z) {t N : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N) (he : Even N) {w : ℝ} (hw : w ≤ 1) (hD : boxTwo Z t N ≤ w) :
    1 - w ≤ Z (2 * t) (2 * N) / Z (2 * t) N ^ 2 ∧ 1 - w ≤ Z (2 * t) (2 * N) / Z t (2 * N) ^ 2 := by
  have hA := h.pos t N ht hN
  have hT := h.pos (2 * t) N (by omega) hN
  have hB := h.pos t (2 * N) ht (by omega)
  have h1 := (h.time N hN).sq_le ht
  have h2 := h.space_sq_le ht hN he
  have h3 : (1 - w) * Z t N ^ 4 ≤ Z (2 * t) (2 * N) := by
    rw [← le_div_iff₀ (by positivity)]; unfold boxTwo at hD; linarith
  have k : ∀ {x : ℝ}, 0 < x → x ≤ Z t N ^ 2 → 1 - w ≤ Z (2 * t) (2 * N) / x ^ 2 := fun {x} hx hxA => by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h3
    calc x ^ 2 ≤ (Z t N ^ 2) ^ 2 := pow_le_pow_left₀ hx.le hxA 2
      _ = _ := by ring
  exact ⟨k hT h1, k hB h2⟩

/-- **Doubling both directions squares the defect**, with no exchange of the directions. -/
theorem step (h : TwoWay Z) {t N : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N) (he : Even N) {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 20)
    (hD : boxTwo Z t N ≤ w) : boxTwo Z (2 * t) (2 * N) ≤ 5 * w ^ 2 := by
  obtain ⟨p1, p2⟩ := h.parts ht hN he (by linarith) hD
  have hB := h.pos t (2 * N) ht (by omega)
  have hV := h.pos (2 * t) (2 * N) (by omega) (by omega)
  have hQ := h.pos t (2 * (2 * N)) ht (by omega)
  have hb := h.pos (2 * t) (2 * (2 * N)) (by omega) (by omega)
  have d1 := h.space_double (t := 2 * t) (by omega) hN he (by linarith) p1
  have q1 := (le_div_iff₀ (by positivity)).1 p2
  have q2 := (le_div_iff₀ (by positivity)).1 d1
  have m := mixed hQ hB hw0 hw q1 q2 (h.space_sq_le ht (by omega) (even_two_mul _))
  have d2 := (h.time (2 * (2 * N)) (by omega)).double ht hQ hb (by linarith) m
  have q3 := (le_div_iff₀ (by positivity)).1 d2
  unfold boxTwo
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  set V := Z (2 * t) (2 * N)
  set b := Z (2 * t) (2 * (2 * N))
  have hw2 : w ^ 2 ≤ 1 / 400 := by nlinarith
  have hw2' := sq_nonneg w
  have e1 : ((1 - 2 / 3 * w ^ 2) * V ^ 2) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (sq_nonneg V)) q2 2
  have e2 : 1 - 5 * w ^ 2 ≤ (1 - 2 / 3 * (21 / 10 * w) ^ 2) * (1 - 2 / 3 * w ^ 2) ^ 2 := by
    nlinarith [mul_nonneg hw2' hw2', mul_nonneg hw2' (sub_nonneg.2 hw2), mul_nonneg (mul_nonneg hw2' hw2') (sub_nonneg.2 hw2)]
  calc (1 - 5 * w ^ 2) * V ^ 4 ≤ (1 - 2 / 3 * (21 / 10 * w) ^ 2) * (1 - 2 / 3 * w ^ 2) ^ 2 * V ^ 4 :=
        mul_le_mul_of_nonneg_right e2 (by positivity)
    _ = (1 - 2 / 3 * (21 / 10 * w) ^ 2) * ((1 - 2 / 3 * w ^ 2) * V ^ 2) ^ 2 := by ring
    _ ≤ (1 - 2 / 3 * (21 / 10 * w) ^ 2) * b ^ 2 := mul_le_mul_of_nonneg_left e1 (by nlinarith)
    _ ≤ _ := q3

/-- The defects at the scales `2^k`. -/
theorem scales (h : TwoWay Z) {t N : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N) (he : Even N) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 20)
    (hD : boxTwo Z t N ≤ u) (k : ℕ) : boxTwo Z (2 ^ k * t) (2 ^ k * N) ≤ 1 / 5 * (5 * u) ^ 2 ^ k := by
  induction k with
  | zero => simpa using hD.trans (by linarith)
  | succ k ih =>
    have hx0 : 0 ≤ (5 * u) ^ 2 ^ k := by positivity
    have hx1 : (5 * u) ^ 2 ^ k ≤ 1 / 4 := by
      refine (pow_le_of_le_one (by positivity) (by linarith) (by positivity)).trans (by linarith)
    have h3 := h.step (ht.trans (Nat.le_mul_of_pos_left _ (by positivity))) (hN.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (he.mul_left _) (by positivity) (by linarith) ih
    have e : ∀ m, 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := fun m => by ring
    rw [e, e, pow_succ 2 k, pow_mul]
    refine h3.trans (le_of_eq (by ring))

/-- **One box gives the purity in time at every larger size**, even or odd. -/
theorem purity (h : TwoWay Z) {t N : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N) (he : Even N) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 20)
    (hD : boxTwo Z t N ≤ u) {L : ℕ} (hL : N ≤ L) :
    ∃ k : ℕ, 1 - 3 / 5 * (5 * u) ^ 2 ^ k ≤ Z (2 * (2 ^ k * t)) L / Z (2 ^ k * t) L ^ 2 := by
  have hq : L / N ≠ 0 := (Nat.div_pos hL (by omega)).ne'
  refine ⟨Nat.log 2 (L / N), ?_⟩
  set k := Nat.log 2 (L / N)
  have l1 : 2 ^ k * N ≤ L := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hq)
  have l2 : L < 2 ^ (k + 1) * N := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hw := h.scales ht hN he hu0 hu hD k
  have hx0 : 0 ≤ (5 * u) ^ 2 ^ k := by positivity
  have hx1 : (5 * u) ^ 2 ^ k ≤ 1 / 4 :=
    (pow_le_of_le_one (by positivity) (by linarith) (by positivity)).trans (by linarith)
  have hT2 : 2 ≤ 2 ^ k * t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hm2 : 2 ≤ 2 ^ k * N := hN.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hme : Even (2 ^ k * N) := he.mul_left _
  have l3 : L ≤ 2 * (2 ^ k * N) := by have : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by ring
                                      omega
  have e3 : 3 / 5 * (5 * u) ^ 2 ^ k = 3 * (1 / 5 * (5 * u) ^ 2 ^ k) := by ring
  rw [e3]
  have hw1 : 1 / 5 * (5 * u) ^ 2 ^ k ≤ 1 / 20 := by linarith
  have hw00 : 0 ≤ 1 / 5 * (5 * u) ^ 2 ^ k := by positivity
  generalize 1 / 5 * (5 * u) ^ 2 ^ k = w at hw hw1 hw00
  generalize 2 ^ k * t = τ at hw hT2
  generalize 2 ^ k * N = m at hw hm2 hme l1 l3
  have hL2 : 2 ≤ L := hm2.trans l1
  obtain ⟨p1, -⟩ := h.parts hT2 hm2 hme (by linarith) hw
  obtain ⟨s, hs, s1, s2, -⟩ := h.exists_abs hT2
  obtain ⟨s', hs', s1', s2', s3'⟩ := h.exists_abs (t := 2 * τ) (by omega)
  have sp : ∀ n, 2 ≤ n → 0 < s n := fun n hn => (h.pos _ _ hT2 hn).trans_le (s1 n hn)
  have sp' : ∀ n, 2 ≤ n → 0 < s' n := fun n hn => (h.pos _ _ (by omega) hn).trans_le (s1' n hn)
  -- the odd sizes
  have o1 := s3' m L hm2 l1 w hw00 (by linarith) (by rwa [s2' _ hm2 hme, s2' _ (by omega) (even_two_mul _)])
  -- between the two sizes
  have a1 := log_le' hs sp hm2 l1
  have a2 := log_le' hs' sp' hL2 l3
  have hA := h.pos τ m hT2 hm2
  have hV := h.pos (2 * τ) (2 * m) (by omega) (by omega)
  have a3 : Real.log (1 - w) + 4 * Real.log (Z τ m) ≤ Real.log (Z (2 * τ) (2 * m)) := by
    have : (1 - w) * Z τ m ^ 4 ≤ Z (2 * τ) (2 * m) := by
      rw [← le_div_iff₀ (by positivity)]; unfold boxTwo at hw; linarith
    have h1 := Real.log_le_log (mul_pos (by linarith) (by positivity)) this
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
    exact_mod_cast h1
  rw [s2 m hm2 hme] at a1
  rw [s2' _ (by omega) (even_two_mul _)] at a2
  have a4 : Real.log (1 - w) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2' : (L : ℝ) ≤ 2 * m := by exact_mod_cast l3
  push_cast at a2
  have a5 : (1 - w) * s L ^ 2 ≤ s' L := by
    rw [← Real.log_le_log_iff (mul_pos (by linarith) (pow_pos (sp L hL2) 2)) (sp' L hL2),
      Real.log_mul (by linarith) (pow_pos (sp L hL2) 2).ne', Real.log_pow]
    push_cast
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 2 * m)
    have b1 : 2 * (m : ℝ) * Real.log (1 - w) ≤ L * Real.log (1 - w) := mul_le_mul_of_nonpos_right hL2' a4
    have b2 := mul_le_mul_of_nonneg_left a3 hL0.le
    nlinarith
  have hZ := h.pos τ L hT2 hL2
  rw [le_div_iff₀ (by positivity)]
  have c1 : Z τ L ^ 2 ≤ s L ^ 2 := pow_le_pow_left₀ hZ.le (s1 L hL2) 2
  calc (1 - 3 * w) * Z τ L ^ 2 ≤ (1 - 2 * w) * (1 - w) * Z τ L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ (1 - 2 * w) * (1 - w) * s L ^ 2 := mul_le_mul_of_nonneg_left c1 (mul_nonneg (by linarith) (by linarith))
    _ = (1 - 2 * w) * ((1 - w) * s L ^ 2) := by ring
    _ ≤ (1 - 2 * w) * s' L := mul_le_mul_of_nonneg_left a5 (by linarith)
    _ ≤ _ := o1

/-- **One box gives one ratio at every larger size**: if `boxTwo Z t N ≤ u` with `0 < u < 1/20` on one box `t × N`, `N` even, then
at every size `L ≥ N` one eigenvalue is left and every other is at most `e^{log(5u)/t}` times it. -/
theorem ratio (h : TwoWay Z) {t N : ℕ} (ht : 2 ≤ t) (hN : 2 ≤ N) (he : Even N) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 20)
    (hD : boxTwo Z t N ≤ u) {L : ℕ} (hL : N ≤ L) {ι : Type*} {lam : ι → ℝ} (h0 : ∀ i, 0 ≤ lam i)
    (hs : ∀ n, 2 ≤ n → HasSum (fun i => lam i ^ n) (Z n L)) :
    ∃ i₀, 0 < lam i₀ ∧ ∀ i, i ≠ i₀ → lam i ≤ Real.exp (Real.log (5 * u) / t) * lam i₀ := by
  obtain ⟨k, hk⟩ := h.purity ht hN he hu0.le hu.le hD hL
  have hT2 : 2 ≤ 2 ^ k * t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  set x := Real.exp (Real.log (5 * u) / t) with hx
  have hx1 : x < 1 := by
    rw [hx, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) ht0
  have e : (5 * u) ^ 2 ^ k = x ^ (2 ^ k * t) := by
    rw [hx, ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) ^ k * t * (Real.log (5 * u) / t) = ((2 ^ k : ℕ) : ℝ) * Real.log (5 * u) by push_cast; field_simp,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hy : x ^ (2 ^ k * t) ≤ 1 / 4 := by
    rw [← e]; exact (pow_le_of_le_one (by positivity) (by linarith) (by positivity)).trans (by linarith)
  obtain ⟨i₀, h1, h2⟩ := exists_top h0 (by omega) (hs _ hT2) (hs (2 * (2 ^ k * t)) (by omega)) (h.pos _ _ hT2 (hN.trans hL))
    (u := 3 / 5 * x ^ (2 ^ k * t)) (by linarith) (by rw [← e]; exact hk)
  refine ⟨i₀, h1, fun i hi => le_of_pow_le_pow_left₀ (n := 2 ^ k * t) (by omega) (mul_nonneg (Real.exp_pos _).le h1.le) ?_⟩
  rw [mul_pow]
  refine (h2 i hi).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1.le _))
  have hp : 0 < x ^ (2 ^ k * t) := pow_pos (Real.exp_pos _) _
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end TwoWay

/-! ## The defect in the size alone is blind -/

/-- **The defect in the size alone does not give a gap**: `Z t N = 2^N`, two states of equal energy at each point, is `TwoWay`, has
`Z t (2N) = Z t N ^ 2` for all `t` and `N`, and its purity in time is `2^{-N}` at every time. -/
theorem space_defect_blind : ∃ Z : ℕ → ℕ → ℝ, TwoWay Z ∧ (∀ t N, 1 - Z t (2 * N) / Z t N ^ 2 = 0) ∧
    ∀ t N, Z (2 * t) N / Z t N ^ 2 = (1 / 2) ^ N := by
  refine ⟨fun _ N => 2 ^ N, ⟨fun _ _ _ _ => by positivity, fun N _ => ?_, fun t _ => ?_⟩, fun t N => ?_, fun t N => ?_⟩
  · refine ⟨Fin (2 ^ N), fun _ => 1, fun _ => zero_le_one, fun n _ => ?_⟩
    have := hasSum_fintype fun _ : Fin (2 ^ N) => (1 : ℝ) ^ n
    simpa using this
  · refine ⟨Unit, fun _ => 2, fun N _ => ?_⟩
    simpa using hasSum_fintype fun _ : Unit => (2 : ℝ) ^ N
  · have : (2 : ℝ) ^ (2 * N) = (2 ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
    beta_reduce
    rw [this, div_self (by positivity), sub_self]
  · have : (2 : ℝ) ^ N ≠ 0 := by positivity
    show (2 : ℝ) ^ N / (2 ^ N) ^ 2 = _
    rw [one_div, inv_pow]
    field_simp

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.TwoWay.step
#print axioms RH.GravityLaw.CircleBox.TwoWay.purity
#print axioms RH.GravityLaw.CircleBox.TwoWay.ratio
#print axioms RH.GravityLaw.CircleBox.space_defect_blind
