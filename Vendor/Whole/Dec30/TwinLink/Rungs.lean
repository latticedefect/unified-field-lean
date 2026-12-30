import Vendor.Whole.Dec30.TwinLink.TwinSquare

/-!
# The rungs of the prime pairs: the twin link at every gap

Tom, 2026-12-30: "can't we track the levels rungs to primes by the twin primes and the size of the strip? e.g. 11-13 = 1, 163-167 = 4",
"23-29 = 5", "Write the Lean".

A pair of primes is `p, q = m ∓ h`: a middle `m` and a rung `h`, half the gap. Tom's numbers are the two measures of the rung. At `163, 167` the
pair stands `h² = 4` below the square of its middle, `163 · 167 = 165² − 4`; at `23, 29` its strip, the numbers strictly between, has `2h − 1 = 5`
members; at the twins `11, 13` both are 1. They are one quantity: `h² = 1 + 3 + ⋯ + (2h − 1)`, each rung adding its strip, so `23 · 29 = 26² − 9`
and `9 = 4 + 5`.

**What was there**, used by name: `twin_square`, `twin_link`, `twin_phase` (rung 1, `TwinSquare.lean`); Hecke's recursion
`RH.BilliardBound.HeckeRec.coprime_prime` and the table waves' Hecke systems `HeckeWave.lambda`; the band of light at a prime,
`RH.TrappedLight.between` (`2√l < l^σ + l^{1−σ} < l + 1` for `0 < σ < 1`, `σ ≠ ½`) and `RH.TrappedLight.free_is_vacuum` (the value `l + 1` only at
`σ = 0, 1`).

**1. The rung.** `rung_square`: `(m − h)(m + h) + h² = m²`. `strip_card`: strictly between `m − h` and `m + h` lie `2h − 1` numbers.
`square_is_strips`, `rung_adds_strip`: `h²` is the sum of the strips of the rungs `1, …, h`. `three_pairs`: Tom's three pairs.

**2. The link at every rung.** `rung_link`, `wave_rung_link`: for any Hecke system, and so for every table wave, `b(m − h) b(m + h) = b(m² − h²)`:
the wave reads a pair of the rung `h` at `h²` below the square of the middle. `twin_link` is `h = 1`.

**3. The strip is the height over trapped light.** `pair_as_exponent`: the pair `p < q` is the exponent pair `l^σ, l^{1−σ}` of the level
`l = pq` at `σ = log p / log(pq)`. `pair_in_band`: that `σ` lies in `(0, ½)` and the pair is light in the band, `2√(pq) < p + q < pq + 1`.
`strip_is_height`, `rung_height`: it stands `(q − p)² = 4h²` over Ramanujan's bound and `(p − 1)(q − 1)` under the vacuum. `pair_sinh`: the
height is the heat, `sinh(½ log(q/p)) = (q − p)/(2√(pq))`, at the rung `h` `h/√(pq)` (`rung_sinh`). `clock_turn`: so the clock turn
`log(q/p)` is `2 arsinh(h/√(pq))`, the rung over the level.

**4. The phase at every rung.** `rung_phase`: for `2h ≤ K`, `4π√(K² − h²)` lies within `πh⁴/K³` below `4πK − 2πh²/K`; Kuznetsov's first term meets
a pair of the rung `h` with middle `K` at the phase `−2πh²/K`. `rung_one` gives `twin_phase` back; `rung_phase_163` (`660π − 8π/165`) and
`rung_phase_23` (`104π − 9π/13`) are Tom's other two pairs.

**5. Only the twins' middle is the vacuum.** `middle_is_light_iff`: on the strip `0 ≤ σ ≤ 1` light at `p` takes the value `p + h` (`h ≥ 1`)
exactly when `h = 1`. The middle of the rung `h` above the lower prime is `p + h`, so only at rung 1 is it free light's value at `p`.

**`rung_chain`** states 1 to 5 at once.

**Computed, not Lean** (`compute/pair_primes_2026-12-29/`, all 2,202 LMFDB level-one waves, Kuznetsov with no free parameter): the two-prime
link is a function of the clock turn `r log(q/p)`, and by rung it falls as twins `−0.0624 ± 0.0049` (predicted `−0.0604`), cousins
`−0.0440 ± 0.0045` (`−0.0424`), sexy pairs `−0.0212 ± 0.0033` (`−0.0224`).

**What it teaches.** A pair of primes is light in the band between Ramanujan's bound and the vacuum, read at the level `pq`. Its height over the
bound is `4h²`, the strip of its rung, and the twins are the pairs nearest the line. The wave's link, Kuznetsov's phase and the heat all see the pair
through `h²` against the level `pq`. Only rung 1 also has its middle on the vacuum, which is why the twin link joins to the count `p + 1` of the
icosian steps (`steps_are_vacuum`); the higher rungs keep the square and the phase, not the vacuum.

**Triviality check.** `rung_square`, `square_is_strips`, `strip_is_height` and `rung_height` are identities; `rung_link` is one use of Hecke's
recursion; `pair_in_band` is `between` at `σ = log p / log(pq)`; `pair_sinh` and `clock_turn` are identities of `sinh` and `arsinh`. The estimate is
`rung_phase`; the one statement with content beyond algebra is `middle_is_light_iff`, read against `steps_are_vacuum`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open RH.BilliardBound (HeckeRec HeckeWave)

/-! ## 1. The rung -/

/-- **The rung square**: a pair `m ∓ h` stands `h²` below the square of its middle. -/
theorem rung_square (m h : ℕ) (hle : h ≤ m) : (m - h) * (m + h) + h ^ 2 = m ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]; ring

theorem rung_product (m h : ℕ) (hle : h ≤ m) : (m - h) * (m + h) = m ^ 2 - h ^ 2 :=
  Nat.eq_sub_of_add_eq (rung_square m h hle)

/-- **The strip of the rung `h`**: strictly between `m − h` and `m + h` lie `2h − 1` numbers. -/
theorem strip_card (m h : ℕ) (hh : 1 ≤ h) (hle : h ≤ m) : (Finset.Ioo (m - h) (m + h)).card = 2 * h - 1 := by
  rw [Nat.card_Ioo]; omega

/-- **The square is the strips of the rungs below it**: `h² = 1 + 3 + ⋯ + (2h − 1)`. -/
theorem square_is_strips (h : ℕ) : ∑ k ∈ Finset.range h, (2 * k + 1) = h ^ 2 := by
  induction h with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Each rung adds its strip**: `(h + 1)² = h² + (2(h + 1) − 1)`. -/
theorem rung_adds_strip (h : ℕ) : (h + 1) ^ 2 = h ^ 2 + (2 * (h + 1) - 1) := by
  rw [show 2 * (h + 1) - 1 = 2 * h + 1 by omega]; ring

/-- **Tom's three pairs.** `11, 13`: rung 1, `11 · 13 = 12² − 1`, strip 1. `163, 167`: rung 2, `163 · 167 = 165² − 4`, strip 3. `23, 29`: rung 3,
`23 · 29 = 26² − 9`, strip 5, and `9 = 4 + 5`. -/
theorem three_pairs :
    (Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 * 13 + 1 ^ 2 = 12 ^ 2 ∧ (Finset.Ioo 11 13).card = 1) ∧
    (Nat.Prime 163 ∧ Nat.Prime 167 ∧ 163 * 167 + 2 ^ 2 = 165 ^ 2 ∧ (Finset.Ioo 163 167).card = 3) ∧
    (Nat.Prime 23 ∧ Nat.Prime 29 ∧ 23 * 29 + 3 ^ 2 = 26 ^ 2 ∧ (Finset.Ioo 23 29).card = 5 ∧ 3 ^ 2 = 2 ^ 2 + 5) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by rw [Nat.card_Ioo]⟩,
    ⟨by norm_num, by norm_num, by norm_num, by rw [Nat.card_Ioo]⟩,
    ⟨by norm_num, by norm_num, by norm_num, by rw [Nat.card_Ioo], by norm_num⟩⟩

/-! ## 2. The link at every rung -/

/-- **The link at every rung**: for any Hecke system and primes `m − h`, `m + h` with `h ≥ 1`, `b(m − h) b(m + h) = b(m² − h²)`. At `h = 1` it is
`twin_link`. -/
theorem rung_link {b : ℕ → ℂ} (hb : HeckeRec b) {m h : ℕ} (hh : 1 ≤ h) (hle : h ≤ m)
    (hp : (m - h).Prime) (hq : (m + h).Prime) : b (m - h) * b (m + h) = b (m ^ 2 - h ^ 2) := by
  have hnd : ¬ (m - h) ∣ (m + h) := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
    omega
  rw [← rung_product m h hle, hb.coprime_prime hp (by omega) hnd]

/-- **Every table wave reads every rung**: its Hecke-normalised coefficients satisfy `b(m − h) b(m + h) = b(m² − h²)` at every pair of primes
`m ∓ h`. -/
theorem wave_rung_link {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ m r : ℕ, 1 ≤ r → r ≤ m → (m - r).Prime → (m + r).Prime → b (m - r) * b (m + r) = b (m ^ 2 - r ^ 2) := by
  obtain ⟨_, b, _, hb, _, _, hbp, _⟩ := h.lambda
  exact ⟨b, hb, hbp, fun m r h1 h2 hp hq => rung_link hb h1 h2 hp hq⟩

/-! ## 3. The strip is the height over trapped light -/

/-- The exponent at which the pair `p, q` is the exponent pair of the level `pq`: `σ = log p / log(pq)`. -/
def pairExp (p q : ℝ) : ℝ := Real.log p / Real.log (p * q)

/-- **A pair is an exponent pair of its level**: `(pq)^σ = p` and `(pq)^{1−σ} = q` at `σ = pairExp p q`. -/
theorem pair_as_exponent {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    (p * q) ^ pairExp p q = p ∧ (p * q) ^ (1 - pairExp p q) = q := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hl : 0 < Real.log (p * q) := Real.log_pos (by nlinarith)
  have e : Real.log (p * q) * (Real.log p / Real.log (p * q)) = Real.log p := by field_simp
  have h1 : (p * q) ^ pairExp p q = p := by
    rw [Real.rpow_def_of_pos (by positivity), pairExp, e, Real.exp_log hp0]
  refine ⟨h1, ?_⟩
  rw [Real.rpow_sub (by positivity), Real.rpow_one, h1]
  field_simp

/-- **A pair of distinct primes is light in the band**: its exponent lies in `(0, ½)`, and read at its level `pq` it is focused and gets away,
`2√(pq) < p + q < pq + 1` (`RH.TrappedLight.between`): over trapped light, Ramanujan's bound at `Re = ½`, and under free light, the vacuum. -/
theorem pair_in_band {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    0 < pairExp p q ∧ pairExp p q < 1 / 2 ∧ 2 * √(p * q) < p + q ∧ p + q < p * q + 1 := by
  have hq : 1 < q := by linarith
  have hlp : 0 < Real.log p := Real.log_pos hp
  have hlq : Real.log p < Real.log q := Real.log_lt_log (by linarith) hpq
  have hl : Real.log (p * q) = Real.log p + Real.log q :=
    Real.log_mul (by positivity : (0 : ℝ) < p).ne' (by positivity : (0 : ℝ) < q).ne'
  have hs0 : 0 < pairExp p q := by
    unfold pairExp; rw [hl]; exact div_pos hlp (by linarith)
  have hs1 : pairExp p q < 1 / 2 := by
    unfold pairExp; rw [hl, div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨a, b⟩ := RH.TrappedLight.between (p := p * q) (by nlinarith) hs0 (by linarith) hs1.ne
  rw [(pair_as_exponent hp hq).1, (pair_as_exponent hp hq).2] at a b
  exact ⟨hs0, hs1, a, b⟩

/-- **The height of a pair**: `(p + q)² − 4pq = (q − p)²` over Ramanujan's bound, and `pq + 1 − (p + q) = (p − 1)(q − 1)` under the vacuum. -/
theorem strip_is_height (p q : ℝ) :
    (p + q) ^ 2 - 4 * (p * q) = (q - p) ^ 2 ∧ p * q + 1 - (p + q) = (p - 1) * (q - 1) := ⟨by ring, by ring⟩

/-- **At the rung `h` the height is `4h²`.** -/
theorem rung_height (m h : ℝ) : ((m - h) + (m + h)) ^ 2 - 4 * ((m - h) * (m + h)) = 4 * h ^ 2 := by ring

/-- `exp(½ log x) = √x` for `x > 0`. -/
theorem exp_half_log {x : ℝ} (hx : 0 < x) : Real.exp (Real.log x / 2) = √x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; congr 1; ring

/-- **The heat of a pair**: `sinh(½ log(q/p)) = (q − p)/(2√(pq))`. With `RH.TrappedLight.latitude`, `(σ − ½) log(pq) = −½ log(q/p)` at
`σ = pairExp p q`: the pair's latitude is imaginary, and its `sinh²` is the height over the bound divided by `4pq`. -/
theorem pair_sinh {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.sinh (Real.log (q / p) / 2) = (q - p) / (2 * √(p * q)) := by
  have hsp : 0 < √p := Real.sqrt_pos.2 hp
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  have hp2 : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hq2 : √q ^ 2 = q := Real.sq_sqrt hq.le
  rw [Real.sinh_eq, Real.exp_neg, exp_half_log (div_pos hq hp), Real.sqrt_div hq.le, Real.sqrt_mul hp.le]
  field_simp
  simp only [hp2, hq2]

/-- **At the rung `h`**: `sinh(½ log((m + h)/(m − h))) = h/√((m − h)(m + h))`. -/
theorem rung_sinh {m h : ℝ} (hp : 0 < m - h) (hh : 0 ≤ h) :
    Real.sinh (Real.log ((m + h) / (m - h)) / 2) = h / √((m - h) * (m + h)) := by
  rw [pair_sinh hp (by linarith)]
  have : 0 < √((m - h) * (m + h)) := Real.sqrt_pos.2 (by nlinarith)
  field_simp
  ring

/-- **The clock turn is the rung over the level**: `log(q/p) = 2 arsinh((q − p)/(2√(pq)))`; at the rung `h`, `2 arsinh(h/√(pq))`. -/
theorem clock_turn {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.log (q / p) = 2 * Real.arsinh ((q - p) / (2 * √(p * q))) := by
  rw [← pair_sinh hp hq, Real.arsinh_sinh]; ring

/-! ## 4. The phase at every rung -/

/-- **The phase at every rung**: for `0 < h` and `2h ≤ K`, `4π√(K² − h²)` lies within `πh⁴/K³` below `4πK − 2πh²/K`. With `K` whole, `4πK` is whole
turns, so Kuznetsov's first term `J_{2it}(4π√(pq))` meets every pair of the rung `h` with middle `K` at the phase `−2πh²/K`. -/
theorem rung_phase {K h : ℝ} (hh : 0 < h) (hK : 2 * h ≤ K) :
    4 * π * K - 2 * π * h ^ 2 / K - π * h ^ 4 / K ^ 3 ≤ 4 * π * √(K ^ 2 - h ^ 2) ∧
      4 * π * √(K ^ 2 - h ^ 2) ≤ 4 * π * K - 2 * π * h ^ 2 / K := by
  have hK0 : 0 < K := by linarith
  have hK2 : 4 * h ^ 2 ≤ K ^ 2 := by nlinarith
  have hu : √(K ^ 2 - h ^ 2) ≤ K - h ^ 2 / (2 * K) := by
    rw [Real.sqrt_le_left (by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith)]
    have : (K - h ^ 2 / (2 * K)) ^ 2 = K ^ 2 - h ^ 2 + h ^ 4 / (4 * K ^ 2) := by field_simp; ring
    rw [this]
    have : 0 ≤ h ^ 4 / (4 * K ^ 2) := by positivity
    linarith
  have hl : K - h ^ 2 / (2 * K) - h ^ 4 / (4 * K ^ 3) ≤ √(K ^ 2 - h ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have e : (K - h ^ 2 / (2 * K) - h ^ 4 / (4 * K ^ 3)) ^ 2
        = K ^ 2 - h ^ 2 - h ^ 4 * (4 * K ^ 4 - 4 * h ^ 2 * K ^ 2 - h ^ 4) / (16 * K ^ 6) := by field_simp; ring
    rw [e]
    have hA : 4 * h ^ 2 * K ^ 2 ≤ K ^ 4 := by nlinarith
    have hB : h ^ 4 ≤ K ^ 4 := by nlinarith
    have : 0 ≤ h ^ 4 * (4 * K ^ 4 - 4 * h ^ 2 * K ^ 2 - h ^ 4) / (16 * K ^ 6) := by
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by positivity)
      nlinarith
    linarith
  have hπ : 0 < π := Real.pi_pos
  constructor
  · have : 4 * π * (K - h ^ 2 / (2 * K) - h ^ 4 / (4 * K ^ 3)) = 4 * π * K - 2 * π * h ^ 2 / K - π * h ^ 4 / K ^ 3 := by
      field_simp; ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hl (by positivity)
  · have : 4 * π * (K - h ^ 2 / (2 * K)) = 4 * π * K - 2 * π * h ^ 2 / K := by field_simp; ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- **Rung 1 is the twins**: `rung_phase` at `h = 1` is `twin_phase`. -/
theorem rung_one {K : ℝ} (hK : 2 ≤ K) :
    4 * π * K - 2 * π / K - π / K ^ 3 ≤ 4 * π * √(K ^ 2 - 1) ∧ 4 * π * √(K ^ 2 - 1) ≤ 4 * π * K - 2 * π / K := by
  have h := rung_phase (K := K) (h := 1) one_pos (by linarith)
  simpa using h

/-- **At `163, 167`** (rung 2, middle 165): `4π√(163 · 167)` is `660π` (330 whole turns) less `8π/165`, to within `16π/165³`. -/
theorem rung_phase_163 :
    660 * π - 8 * π / 165 - 16 * π / 165 ^ 3 ≤ 4 * π * √(163 * 167) ∧ 4 * π * √(163 * 167) ≤ 660 * π - 8 * π / 165 := by
  have h := rung_phase (K := 165) (h := 2) (by norm_num) (by norm_num)
  have e : (165 : ℝ) ^ 2 - 2 ^ 2 = 163 * 167 := by norm_num
  rw [e] at h
  constructor
  · have : 4 * π * 165 - 2 * π * 2 ^ 2 / 165 - π * 2 ^ 4 / 165 ^ 3 = 660 * π - 8 * π / 165 - 16 * π / 165 ^ 3 := by ring
    linarith [h.1]
  · have : 4 * π * 165 - 2 * π * 2 ^ 2 / 165 = 660 * π - 8 * π / 165 := by ring
    linarith [h.2]

/-- **At `23, 29`** (rung 3, middle 26): `4π√(23 · 29)` is `104π` (52 whole turns) less `9π/13`, to within `81π/26³`. -/
theorem rung_phase_23 :
    104 * π - 9 * π / 13 - 81 * π / 26 ^ 3 ≤ 4 * π * √(23 * 29) ∧ 4 * π * √(23 * 29) ≤ 104 * π - 9 * π / 13 := by
  have h := rung_phase (K := 26) (h := 3) (by norm_num) (by norm_num)
  have e : (26 : ℝ) ^ 2 - 3 ^ 2 = 23 * 29 := by norm_num
  rw [e] at h
  constructor
  · have : 4 * π * 26 - 2 * π * 3 ^ 2 / 26 - π * 3 ^ 4 / 26 ^ 3 = 104 * π - 9 * π / 13 - 81 * π / 26 ^ 3 := by ring
    linarith [h.1]
  · have : 4 * π * 26 - 2 * π * 3 ^ 2 / 26 = 104 * π - 9 * π / 13 := by ring
    linarith [h.2]

/-! ## 5. Only the twins' middle is the vacuum -/

/-- **Only the twins' middle is light at the lower prime.** On the strip `0 ≤ σ ≤ 1` light at `p` takes values at most `p + 1`, the vacuum
(`RH.TrappedLight.free_is_vacuum`). The middle of the rung `h ≥ 1` above `p` is `p + h`; it is such a value exactly when `h = 1`. -/
theorem middle_is_light_iff {p : ℝ} (hp : 1 < p) {h : ℝ} (hh : 1 ≤ h) :
    (∃ σ ∈ Set.Icc (0 : ℝ) 1, p ^ σ + p ^ (1 - σ) = p + h) ↔ h = 1 := by
  constructor
  · rintro ⟨σ, ⟨h0, h1⟩, he⟩
    have hp0 : 0 < p := by linarith
    have a : 1 ≤ p ^ σ := Real.one_le_rpow hp.le h0
    have b : 1 ≤ p ^ (1 - σ) := Real.one_le_rpow hp.le (by linarith)
    have m : p ^ σ * p ^ (1 - σ) = p := by rw [← Real.rpow_add hp0, add_sub_cancel, Real.rpow_one]
    nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)]
  · rintro rfl
    exact ⟨0, ⟨le_refl _, zero_le_one⟩, ((RH.TrappedLight.free_is_vacuum hp 0).1).2 (Or.inl rfl)⟩

/-! ## The rungs, start to finish -/

/-- **The rungs of the prime pairs.** (1) A pair `m ∓ h` stands `h²` below the square of its middle, its strip has `2h − 1` members, and `h²` is
the strips of the rungs `1, …, h`. (2) Every table wave reads it at `m² − h²`. (3) Read at its level `pq` the pair is light in the band, `4h²` over
Ramanujan's bound, with heat `sinh(½ log(q/p)) = h/√(pq)` and clock turn `log(q/p) = 2 arsinh(h/√(pq))`. (4) Kuznetsov's first term meets it at
the phase `−2πh²/K`. (5) Only at rung 1 is the middle the vacuum at the lower prime. Tom's pairs `11, 13`, `163, 167`, `23, 29` are rungs 1, 2, 3. -/
theorem rung_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    -- (1) the rung
    (∀ m h : ℕ, h ≤ m → (m - h) * (m + h) + h ^ 2 = m ^ 2) ∧
    (∀ m h : ℕ, 1 ≤ h → h ≤ m → (Finset.Ioo (m - h) (m + h)).card = 2 * h - 1) ∧
    (∀ h : ℕ, ∑ k ∈ Finset.range h, (2 * k + 1) = h ^ 2) ∧
    -- (2) the link at every rung
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ m r : ℕ, 1 ≤ r → r ≤ m → (m - r).Prime → (m + r).Prime → b (m - r) * b (m + r) = b (m ^ 2 - r ^ 2)) ∧
    -- (3) the band, the height, the heat and the clock
    (∀ p q : ℝ, 1 < p → p < q →
      0 < pairExp p q ∧ pairExp p q < 1 / 2 ∧ 2 * √(p * q) < p + q ∧ p + q < p * q + 1) ∧
    (∀ m h : ℝ, ((m - h) + (m + h)) ^ 2 - 4 * ((m - h) * (m + h)) = 4 * h ^ 2) ∧
    (∀ m h : ℝ, 0 < m - h → 0 ≤ h → Real.sinh (Real.log ((m + h) / (m - h)) / 2) = h / √((m - h) * (m + h))) ∧
    (∀ p q : ℝ, 0 < p → 0 < q → Real.log (q / p) = 2 * Real.arsinh ((q - p) / (2 * √(p * q)))) ∧
    -- (4) the phase
    (∀ K h : ℝ, 0 < h → 2 * h ≤ K → 4 * π * K - 2 * π * h ^ 2 / K - π * h ^ 4 / K ^ 3 ≤ 4 * π * √(K ^ 2 - h ^ 2) ∧
      4 * π * √(K ^ 2 - h ^ 2) ≤ 4 * π * K - 2 * π * h ^ 2 / K) ∧
    -- (5) only the twins' middle is the vacuum
    (∀ p h : ℝ, 1 < p → 1 ≤ h → ((∃ σ ∈ Set.Icc (0 : ℝ) 1, p ^ σ + p ^ (1 - σ) = p + h) ↔ h = 1)) ∧
    -- Tom's three pairs
    ((Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 * 13 + 1 ^ 2 = 12 ^ 2 ∧ (Finset.Ioo 11 13).card = 1) ∧
      (Nat.Prime 163 ∧ Nat.Prime 167 ∧ 163 * 167 + 2 ^ 2 = 165 ^ 2 ∧ (Finset.Ioo 163 167).card = 3) ∧
      (Nat.Prime 23 ∧ Nat.Prime 29 ∧ 23 * 29 + 3 ^ 2 = 26 ^ 2 ∧ (Finset.Ioo 23 29).card = 5 ∧ 3 ^ 2 = 2 ^ 2 + 5)) :=
  ⟨rung_square, strip_card, square_is_strips, wave_rung_link hw, fun _ _ hp hpq => pair_in_band hp hpq, rung_height,
    fun _ _ hp hh => rung_sinh hp hh, fun _ _ hp hq => clock_turn hp hq, fun _ _ hh hK => rung_phase hh hK,
    fun _ _ hp hh => middle_is_light_iff hp hh, three_pairs⟩

end RH.TwinLink
