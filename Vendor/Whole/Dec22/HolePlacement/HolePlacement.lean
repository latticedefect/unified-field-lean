import Vendor.Whole.Dec14.TensorPhysics.TensorPhysics
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.MeanWidth

/-!
# The holes placed in OpenAI's geometry

OpenAI's ERH proof measures a prime `q` by a `Band`: finitely many intervals of positive reals that cover every `x > 0`
up to a power of `q`, with total log-length `log q` (`Band.Fundamental q`). Their tensor geometry prices a bit shared by
sites in a Euclidean space by the mean width `W` of the sites (`W_pair`: two sites cost their distance).

* **A hole is a band** (`holeBand_fundamental`, `holeBand_horizons`): the radii between the two horizons of the rung `q + 1`,
  `[1/2, q/2]`, form a fundamental band for `q`.
* **Holes stack** (`stackBand_fundamental`): the hole of `m` followed by the hole of `n` dilated by `m` is a fundamental band
  for `m n`, of log-length `log m + log n`.
* **Two primes cannot share one line** (`covers_two_primes`, `short_band_two_primes`): for distinct primes `p`, `q`, the
  dilations by `p` and `q` together carry every `x > 0` into any interval of positive length, so a band of any log-length
  `ε > 0` already covers modulo both.
* **Products do not see the angle** (`width_product`): two segments from one point, of lengths `log p` and `log q`, have a
  Minkowski sum of mean width `log (p q)` in every direction. **One shared bit does** (`width_shared_bit`): a bit shared by
  the common point and the two far ends costs `(log p + log q + d)/2`, `d` the distance between the far ends.

On the proof path: joins the hole of the rung `q + 1` (`RH.OpenAIERH.Tensor.rung_horizons`) to OpenAI's band and mean width,
through `RH.TensorPhysics.band_eq_horizon_ratio`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HolePlacement

open Real Set OAI.NumberTheory.ExtendedRiemannHypothesis.Primes RH.OpenAIERH.Tensor

/-! ## One hole is one band -/

/-- The band with one interval `[a, b]`. -/
def single (a b : ℝ) (ha : 0 < a) (hab : a < b) : Band where
  intervals := {(a, b)}
  pos := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact ha
  lt := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact hab
  separated := by
    intro i hi j hj hij
    rw [Finset.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij

/-- The hole of degree `q`: the radii from its inner horizon `1/2` to its outer horizon `q/2`. -/
def holeBand (q : ℝ) (hq : 1 < q) : Band := single (1 / 2) (q / 2) (by norm_num) (by linarith)

/-- The endpoints of `holeBand q` are the two horizons of the rung `q + 1`. -/
theorem holeBand_horizons {q : ℝ} (hq : 1 < q) :
    (holeBand q hq).intervals =
      {(kerrRm (rungMass (q + 1)) (rungSpin (q + 1)), kerrRp (rungMass (q + 1)) (rungSpin (q + 1)))} := by
  obtain ⟨h1, h2⟩ := rung_horizons (D := q + 1) (by linarith)
  rw [h1, h2, show (q + 1 - 1) / 2 = q / 2 by ring]
  rfl

/-- `[a, a r]` meets every orbit of the dilation by `r`. -/
theorem covers_Icc {a r : ℝ} (ha : 0 < a) (hr : 1 < r) {x : ℝ} (hx : 0 < x) :
    ∃ n : ℤ, x * r ^ n ∈ Icc a (a * r) := by
  have hr0 : 0 < r := by linarith
  have hlr : 0 < log r := log_pos hr
  set t := (log a - log x) / log r with ht
  have htr : t * log r = log a - log x := by rw [ht]; field_simp
  have hz : 0 < r ^ ⌈t⌉ := zpow_pos hr0 _
  have hpos : 0 < x * r ^ ⌈t⌉ := mul_pos hx hz
  have hlog : log (x * r ^ ⌈t⌉) = log x + ⌈t⌉ * log r := by
    rw [log_mul hx.ne' hz.ne', log_zpow]
  have h1 : t * log r ≤ ⌈t⌉ * log r := mul_le_mul_of_nonneg_right (Int.le_ceil t) hlr.le
  have h2 : (⌈t⌉ : ℝ) * log r < (t + 1) * log r := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one t) hlr
  rw [add_mul, one_mul] at h2
  refine ⟨⌈t⌉, ?_, ?_⟩
  · rw [← log_le_log_iff ha hpos, hlog]
    linarith
  · rw [← log_le_log_iff hpos (mul_pos ha hr0), hlog, log_mul ha.ne' hr0.ne']
    linarith

/-- **A hole is a band.** The radii between the two horizons of the rung `q + 1` form a fundamental band for `q`. -/
theorem holeBand_fundamental {q : ℝ} (hq : 1 < q) : (holeBand q hq).Fundamental q where
  covers x hx := by
    obtain ⟨n, hn⟩ := covers_Icc (a := 1 / 2) (by norm_num) hq hx
    refine ⟨n, (Band.mem_carrier _).2 ⟨(1 / 2, q / 2), Finset.mem_singleton_self _, ?_⟩⟩
    rwa [show q / 2 = 1 / 2 * q by ring]
  length := by
    have hq0 : 0 < q := by linarith
    show ∑ i ∈ ({(1 / 2, q / 2)} : Finset (ℝ × ℝ)), (Real.log i.2 - Real.log i.1) = Real.log q
    rw [Finset.sum_singleton, ← log_div (div_pos hq0 two_pos).ne' (by norm_num),
      show q / 2 / (1 / 2) = q by ring]

/-- The log-length of a hole is `log q`, the log of its horizon ratio. -/
theorem holeBand_logLength {q : ℝ} (hq : 1 < q) :
    (holeBand q hq).logLength = Real.log q ∧
      (holeBand q hq).logLength =
        Real.log (kerrRp (rungMass (q + 1)) (rungSpin (q + 1)) / kerrRm (rungMass (q + 1)) (rungSpin (q + 1))) :=
  ⟨(holeBand_fundamental hq).length, RH.TensorPhysics.band_eq_horizon_ratio (holeBand_fundamental hq) hq.le⟩

/-! ## Holes stack -/

/-- The hole of `m`, then the hole of `n` dilated by `m`, beyond the outer horizon `m/2`. -/
def stackBand (m n : ℝ) (hm : 1 < m) (hn : 1 < n) : Band where
  intervals := {(1 / 2, m / 2), (m * (1 / 2), m * (n / 2))}
  pos := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · norm_num
    · exact mul_pos (by linarith) (by norm_num)
  lt := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · dsimp only
      linarith
    · exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
  separated := by
    intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · left
      dsimp only
      linarith
    · right
      dsimp only
      linarith
    · exact absurd rfl hij

/-- **Holes stack.** The hole of `m` followed by the hole of `n` dilated by `m` is a fundamental band for `m n`. -/
theorem stackBand_fundamental {m n : ℝ} (hm : 1 < m) (hn : 1 < n) : (stackBand m n hm hn).Fundamental (m * n) where
  covers x hx := by
    have hmn : 1 < m * n := by nlinarith
    obtain ⟨k, h1, h2⟩ := covers_Icc (a := 1 / 2) (by norm_num) hmn hx
    rw [show (1 : ℝ) / 2 * (m * n) = m * (n / 2) by ring] at h2
    refine ⟨k, (Band.mem_carrier _).2 ?_⟩
    rcases le_total (x * (m * n) ^ k) (m / 2) with h | h
    · exact ⟨(1 / 2, m / 2), Finset.mem_insert_self _ _, h1, h⟩
    · refine ⟨(m * (1 / 2), m * (n / 2)), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, h2⟩
      linarith
  length := by
    have hm0 : 0 < m := by linarith
    have hn0 : 0 < n := by linarith
    have hne : ((1 : ℝ) / 2, m / 2) ≠ (m * (1 / 2), m * (n / 2)) := by
      intro h
      have := congrArg Prod.fst h
      dsimp only at this
      linarith
    show ∑ i ∈ ({(1 / 2, m / 2), (m * (1 / 2), m * (n / 2))} : Finset (ℝ × ℝ)),
      (Real.log i.2 - Real.log i.1) = Real.log (m * n)
    rw [Finset.sum_pair hne]
    dsimp only
    rw [← log_div (div_pos hm0 two_pos).ne' (by norm_num), show m / 2 / (1 / 2) = m by ring,
      ← log_div (mul_pos hm0 (div_pos hn0 two_pos)).ne' (mul_pos hm0 (by norm_num)).ne',
      show m * (n / 2) / (m * (1 / 2)) = n by field_simp, log_mul hm0.ne' hn0.ne']

theorem stackBand_logLength {m n : ℝ} (hm : 1 < m) (hn : 1 < n) :
    (stackBand m n hm hn).logLength = (holeBand m hm).logLength + (holeBand n hn).logLength := by
  rw [(stackBand_fundamental hm hn).length, (holeBand_fundamental hm).length, (holeBand_fundamental hn).length,
    log_mul (by linarith) (by linarith)]

/-! ## Two primes cannot share one line -/

/-- For distinct primes, `log p` and `log q` generate a subgroup of `ℝ` that is not cyclic. -/
theorem not_cyclic_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ ∃ c : ℝ, AddSubgroup.closure ({Real.log p, Real.log q} : Set ℝ) = AddSubgroup.closure {c} := by
  rintro ⟨c, hc⟩
  have h1 : Real.log p ∈ AddSubgroup.closure ({c} : Set ℝ) :=
    hc ▸ AddSubgroup.subset_closure (by simp)
  have h2 : Real.log q ∈ AddSubgroup.closure ({c} : Set ℝ) :=
    hc ▸ AddSubgroup.subset_closure (by simp)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 h1
  obtain ⟨l, hl⟩ := AddSubgroup.mem_closure_singleton.1 h2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hlp : 0 < Real.log p := log_pos hp1
  have hlq : 0 < Real.log q := log_pos hq1
  have key : (l : ℝ) * Real.log p = (k : ℝ) * Real.log q := by
    rw [← hk, ← hl, zsmul_eq_mul, zsmul_eq_mul]
    ring
  have habs : ((l.natAbs : ℕ) : ℝ) * Real.log p = ((k.natAbs : ℕ) : ℝ) * Real.log q := by
    have := congrArg abs key
    rw [abs_mul, abs_mul, abs_of_pos hlp, abs_of_pos hlq] at this
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    exact this
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hl
    linarith
  have hpow : ((p ^ l.natAbs : ℕ) : ℝ) = ((q ^ k.natAbs : ℕ) : ℝ) := by
    push_cast
    apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    rw [Real.log_pow, Real.log_pow, habs]
  have hnat : p ^ l.natAbs = q ^ k.natAbs := by exact_mod_cast hpow
  have hdvd : p ∣ q ^ k.natAbs := hnat ▸ dvd_pow_self p (Int.natAbs_ne_zero.2 hl0)
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hdvd))

/-- For distinct primes, `ℤ log p + ℤ log q` is dense in `ℝ`. -/
theorem dense_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Dense (AddSubgroup.closure ({Real.log p, Real.log q} : Set ℝ) : Set ℝ) :=
  (AddSubgroup.dense_or_cyclic _).resolve_right (not_cyclic_two_primes hp hq hpq)

/-- **Two primes cannot share one line.** For distinct primes `p`, `q`, every `x > 0` is carried into any interval
`(a, b)`, `0 < a < b`, by a product of powers of `p` and `q`. -/
theorem covers_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {x : ℝ} (hx : 0 < x) : ∃ i j : ℤ, x * (p : ℝ) ^ i * (q : ℝ) ^ j ∈ Ioo a b := by
  have hlt : Real.log a - Real.log x < Real.log b - Real.log x := by
    have := log_lt_log ha hab
    linarith
  obtain ⟨g, hg, hlo, hhi⟩ := (dense_two_primes hp hq hpq).exists_between hlt
  obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.1 hg
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hpi : 0 < (p : ℝ) ^ i := zpow_pos hp0 i
  have hqj : 0 < (q : ℝ) ^ j := zpow_pos hq0 j
  have hpos : 0 < x * (p : ℝ) ^ i * (q : ℝ) ^ j := mul_pos (mul_pos hx hpi) hqj
  have hlog : Real.log (x * (p : ℝ) ^ i * (q : ℝ) ^ j) = Real.log x + g := by
    rw [log_mul (mul_pos hx hpi).ne' hqj.ne', log_mul hx.ne' hpi.ne', log_zpow, log_zpow, ← hij, zsmul_eq_mul,
      zsmul_eq_mul]
    ring
  refine ⟨i, j, ?_, ?_⟩
  · rw [← log_lt_log_iff ha hpos, hlog]
    linarith
  · rw [← log_lt_log_iff hpos (by linarith), hlog]
    linarith

/-- Every band covers the positive reals modulo the dilations by two distinct primes together. -/
theorem band_covers_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (B : Band)
    (hB : B.intervals.Nonempty) {x : ℝ} (hx : 0 < x) : ∃ i j : ℤ, x * (p : ℝ) ^ i * (q : ℝ) ^ j ∈ B.carrier := by
  obtain ⟨I, hI⟩ := hB
  obtain ⟨i, j, h⟩ := covers_two_primes hp hq hpq (B.pos I hI) (B.lt I hI) hx
  exact ⟨i, j, (Band.mem_carrier _).2 ⟨I, hI, Ioo_subset_Icc_self h⟩⟩

/-- **No circle for two primes.** One prime closes the line into a circle of length exactly `log p`
(`holeBand_fundamental`); for two distinct primes, a band of every log-length `ε > 0`, however small, already covers. -/
theorem short_band_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Band, B.logLength = ε ∧ ∀ x : ℝ, 0 < x → ∃ i j : ℤ, x * (p : ℝ) ^ i * (q : ℝ) ^ j ∈ B.carrier := by
  have hlt : (1 : ℝ) / 2 < 1 / 2 * Real.exp ε := by
    have := Real.add_one_le_exp ε
    linarith
  refine ⟨single (1 / 2) (1 / 2 * Real.exp ε) (by norm_num) hlt, ?_, fun x hx =>
    band_covers_two_primes hp hq hpq _ (Finset.singleton_nonempty _) hx⟩
  show ∑ i ∈ ({(1 / 2, 1 / 2 * Real.exp ε)} : Finset (ℝ × ℝ)), (Real.log i.2 - Real.log i.1) = ε
  rw [Finset.sum_singleton]
  dsimp only
  rw [log_mul (by norm_num) (Real.exp_pos ε).ne', Real.log_exp]
  ring

/-! ## What the costs see -/

section Width

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open scoped Pointwise

theorem dist_self_add {F : Type*} [NormedAddCommGroup F] (o u : F) : dist o (o + u) = ‖u‖ := by
  rw [dist_eq_norm, show o - (o + u) = -u by abel, norm_neg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [DecidableEq E]

/-- **Products do not see the angle.** Two segments from a common point `o`, along any `u` and `v`, have a Minkowski
sum of mean width `‖u‖ + ‖v‖`. -/
theorem width_product (o u v : E) : W (({o, o + u} : Finset E) + ({0, v} : Finset E)) = ‖u‖ + ‖v‖ := by
  rw [W_add (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _), W_pair, W_pair, dist_self_add,
    dist_zero_left]

/-- With lengths `log p` and `log q`, the product hole has mean width `log (p q)` in every direction. -/
theorem width_product_holes {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (o u v : E) (hu : ‖u‖ = Real.log p)
    (hv : ‖v‖ = Real.log q) : W (({o, o + u} : Finset E) + ({0, v} : Finset E)) = Real.log (p * q) := by
  rw [width_product, hu, hv, log_mul hp.ne' hq.ne']

/-- **One shared bit sees the angle.** A bit shared by `o`, `o + u`, `o + v` costs `(‖u‖ + ‖v‖ + ‖u − v‖)/2`. -/
theorem width_shared_bit (o u v : E) : W {o, o + u, o + v} = (‖u‖ + ‖v‖ + ‖u - v‖) / 2 := by
  rw [W_triangle, dist_self_add, dist_eq_norm, dist_eq_norm, show o + u - (o + v) = u - v by abel,
    show o + v - o = v by abel]
  ring

/-- The distance between the far ends is fixed by the cost of the shared bit, and conversely. -/
theorem dist_of_shared_bit (o u v : E) : dist (o + u) (o + v) = 2 * W {o, o + u, o + v} - ‖u‖ - ‖v‖ := by
  rw [width_shared_bit, dist_eq_norm, show o + u - (o + v) = u - v by abel]
  ring

/-- The shared bit costs between the longer segment and the sum of the two. -/
theorem shared_bit_bounds (o u v : E) :
    max ‖u‖ ‖v‖ ≤ W {o, o + u, o + v} ∧ W {o, o + u, o + v} ≤ ‖u‖ + ‖v‖ := by
  rw [width_shared_bit]
  have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have h2 : ‖u‖ - ‖v‖ ≤ ‖u - v‖ := norm_sub_norm_le u v
  have h3 : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
    have := norm_sub_norm_le v u
    rwa [norm_sub_rev v u] at this
  exact ⟨max_le (by linarith) (by linarith), by linarith⟩

end Width

/-- **The holes placed.** Each hole is OpenAI's band for its degree, with log-length the log of its horizon ratio; holes
stack, so the hole of `m n` has log-length `log m + log n`; two distinct primes cannot be closed on one line, since a band of
every positive log-length covers modulo both. -/
theorem place_holes :
    (∀ q : ℝ, ∀ hq : 1 < q, (holeBand q hq).Fundamental q ∧
      (holeBand q hq).intervals =
        {(kerrRm (rungMass (q + 1)) (rungSpin (q + 1)), kerrRp (rungMass (q + 1)) (rungSpin (q + 1)))}) ∧
    (∀ m n : ℝ, ∀ hm : 1 < m, ∀ hn : 1 < n, (stackBand m n hm hn).Fundamental (m * n) ∧
      (stackBand m n hm hn).logLength = (holeBand m hm).logLength + (holeBand n hn).logLength) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ ε : ℝ, 0 < ε →
      ∃ B : Band, B.logLength = ε ∧ ∀ x : ℝ, 0 < x → ∃ i j : ℤ, x * (p : ℝ) ^ i * (q : ℝ) ^ j ∈ B.carrier :=
  ⟨fun _ hq => ⟨holeBand_fundamental hq, holeBand_horizons hq⟩,
    fun _ _ hm hn => ⟨stackBand_fundamental hm hn, stackBand_logLength hm hn⟩,
    fun _ _ hp hq hpq _ hε => short_band_two_primes hp hq hpq hε⟩

end RH.HolePlacement
