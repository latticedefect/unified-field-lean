import Vendor.Whole.Dec25.RapidityPause.OwnClock

/-!
# The pause and the contraction of words: the same step, and what is missing is one floor

Tom, 2026-12-25: "and isn't this the word contraction solution for yang mills"; 2026-11-23: "we have the light cones and the pull back
which is wordcontraction".

ym_gap's open statement `WordLossContraction` (`.lake/ym_gap/YMGap/LossContraction.lean`, not in this build) asks, for every family, for one
step `s > 0` and one `κ < 1` with `loss (m + 1) ≤ κ · loss m` at arbitrarily late `m`, **the same `κ` for every word**. Its model step has
`κ = 4q/(q + 1)² = sech² η`. Here the loss is `1 − β²`, the squared time dilation of the pause.

* **`steady_contracts`**: under a steady push the loss contracts at every step `s` by exactly that factor, `4q/(q + 1)²` at `q = e^(2κs)`.
* **`shortest_floor`**: at every end the theorem `pause_forever` allows, the push on the shortest axis is at least `1/(2Δ)`: one floor for
  all universes. **`Motion.word_contraction`**: so on the shortest axis the statement has the shape of `WordLossContraction` and is true:
  with the step `√Δ` and `κ = 9/10`, the same for every solution whose lengths settle and every `Δ`.
* **`marginal_ends`**, **`no_middle_floor`**: on the middle axis there is no floor. For every `t` in `[0, 1)` there is an allowed end with
  the pushes `(1 + t)/(2Δ)`, `(1 − t)/(2Δ)`, `0`: as the shortest axis closes the contraction of the middle one tends to `1`.
* `pair_ownTime`: a state of energy `E` against the vacuum is the pair of eigenvalues `1, e^(−Et)`, of velocity `tanh(Et/2)`
  (`YangMills.SurfaceGravity.tanh_half`), so its dilated time is `π/E`. `gap_iff_time`: a gap is one bound on the dilated time of all states.
  This is a restatement of the gap and not a step towards it.

What is not here: any bound for the Yang–Mills theory. The floor of the shortest axis comes from the curvature `2/Δ`, that is from a cell of
fixed size. At weak coupling the gap per lattice step tends to `0` (`TowerPullback`, "What it is: the gap"), as on the middle axis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RapidityPause

open Real Filter Set
open RH.BoostRotation (rapidity kappa_eq_sech_sq)
open RH.RapidityFreeze (one_sub_tanh_sq)
open scoped BigOperators Topology

/-! ## 1. A steady push contracts at every step -/

/-- **The loss `1 − β²` contracts at every step by ym_gap's `4q/(q + 1)²`**, `q = e^(2κs)`. -/
theorem steady_contracts {κ s t : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    1 - tanh (κ * (t + s)) ^ 2 ≤ 4 * exp (2 * (κ * s)) / (exp (2 * (κ * s)) + 1) ^ 2 * (1 - tanh (κ * t) ^ 2) := by
  have hr : rapidity (exp (2 * (κ * s))) = κ * s := by
    unfold rapidity
    rw [log_exp]; ring
  rw [kappa_eq_sech_sq (exp_pos _), hr, one_sub_tanh_sq, one_sub_tanh_sq, div_mul_div_comm, one_mul,
    ← mul_pow]
  have h1 := cosh_pos (κ * s)
  have h2 := cosh_pos (κ * t)
  have h3 : cosh (κ * s) * cosh (κ * t) ≤ cosh (κ * (t + s)) := by
    rw [mul_add, cosh_add, mul_comm (cosh (κ * s))]
    have := mul_nonneg (sinh_nonneg_iff.2 (mul_nonneg hκ ht)) (sinh_nonneg_iff.2 (mul_nonneg hκ hs))
    linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h3 2)

/-! ## 2. The floor on the shortest axis -/

theorem shortest_poly {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : (x - y) ^ 2 + 2 * z * (x + y) - 3 * z ^ 2 ≤ 0) : 0 ≤ 3 * (y - z) ^ 2 + 2 * x * (y + z) - 5 * x ^ 2 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ y = x + u := ⟨y - x, by linarith, by ring⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ z = x + u + v := ⟨z - (x + u), by linarith, by ring⟩
  rcases le_total v x with h | h
  · nlinarith [mul_nonneg hu (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg hx.le hu, mul_nonneg hx.le (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h) hv]

/-- **One floor for all universes**: at every end allowed by `pause_forever` the push on the shortest axis is at least `1/(2Δ)`. Here `l`
is the longest axis, `j` the shortest and `m` the third. -/
theorem shortest_floor {Δ : ℝ} {b : Fin 3 → ℝ} (hR : sliceR b = 2 / Δ) {j m l : Fin 3} (hjm : j ≠ m) (hjl : j ≠ l) (hml : m ≠ l)
    (h1 : b j ≤ b m) (h2 : b m ≤ b l) (hl : push b l ≤ 0) : 1 / (2 * Δ) ≤ push b j := by
  have key : ∀ i i₁ i₂ : Fin 3, i ≠ i₁ → i ≠ i₂ → i₁ ≠ i₂ → push b i = ((exp (2 * b i₁) - exp (2 * b i₂)) ^ 2 +
      2 * exp (2 * b i) * (exp (2 * b i₁) + exp (2 * b i₂)) - 3 * exp (2 * b i) ^ 2) / 4 * exp (-(2 * (b 0 + b 1 + b 2))) := by
    intro i i₁ i₂ n1 n2 n3
    have hc : (i₁ = i + 1 ∧ i₂ = i + 2) ∨ (i₁ = i + 2 ∧ i₂ = i + 1) := by revert i i₁ i₂; decide
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact push_eq b i
    · rw [push_eq b i]; ring
  have hE := exp_pos (-(2 * (b 0 + b 1 + b 2)))
  have e1 : exp (2 * b j) ≤ exp (2 * b m) := exp_le_exp.2 (by linarith)
  have e2 : exp (2 * b m) ≤ exp (2 * b l) := exp_le_exp.2 (by linarith)
  have hsum : push b j + push b m + push b l = sliceR b / 2 := by
    have h3 := push_sum b 0
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at h3
    rw [← h3]
    revert hjm hjl hml
    clear h1 h2 hl e1 e2
    fin_cases j <;> fin_cases m <;> fin_cases l <;> simp <;> ring
  have hpl := key l j m hjl.symm hml.symm hjm
  have hz : (exp (2 * b j) - exp (2 * b m)) ^ 2 + 2 * exp (2 * b l) * (exp (2 * b j) + exp (2 * b m)) - 3 * exp (2 * b l) ^ 2 ≤ 0 := by
    rw [hpl] at hl
    by_contra hn
    have := mul_pos (div_pos (not_le.1 hn) four_pos) hE
    linarith
  have hp := mul_nonneg (shortest_poly (exp_pos _) e1 e2 hz) hE.le
  have e4 : 1 / (2 * Δ) = sliceR b / 4 := by rw [hR]; ring
  rw [e4]
  rw [hpl, key j m l hjm hjl hml, key m j l hjm.symm hml hjl] at hsum
  rw [key j m l hjm hjl hml]
  linarith

/-! ## 3. No floor on the middle axis -/

/-- **The marginal ends.** For `0 ≤ t < 1` there is an end with `³R = 2/Δ` and the pushes `(1 + t)/(2Δ)`, `(1 − t)/(2Δ)`, `0`, the last on the
strictly longest axis. -/
theorem marginal_ends {Δ t : ℝ} (hΔ : 0 < Δ) (h0 : 0 ≤ t) (h1 : t < 1) : ∃ b : Fin 3 → ℝ,
    b 0 ≤ b 1 ∧ b 1 < b 2 ∧ sliceR b = 2 / Δ ∧ push b 0 = (1 + t) / (2 * Δ) ∧ push b 1 = (1 - t) / (2 * Δ) ∧ push b 2 = 0 := by
  have h9 : 0 < 9 - t ^ 2 := by nlinarith
  set z := 8 * Δ / (9 - t ^ 2) with hz
  have hz0 : 0 < z := by positivity
  have hd : Δ = (9 - t ^ 2) * z / 8 := by rw [hz]; field_simp
  set x := (3 + t) * (1 - t) * z / 4 with hx
  set y := (3 - t) * (1 + t) * z / 4 with hy
  have ht1 : 0 < 1 - t := by linarith
  have ht3 : 0 < 3 - t := by linarith
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  have hxy : x ≤ y := by rw [hx, hy]; nlinarith [mul_nonneg h0 hz0.le]
  have hyz : y < z := by rw [hy]; nlinarith [mul_pos (mul_pos ht1 ht1) hz0]
  refine ⟨![log x / 2, log y / 2, log z / 2], by
    show log x / 2 ≤ log y / 2; linarith [log_le_log hx0 hxy], by
    show log y / 2 < log z / 2; linarith [log_lt_log hy0 hyz], ?_⟩
  set b : Fin 3 → ℝ := ![log x / 2, log y / 2, log z / 2] with hb
  have e0 : exp (2 * b 0) = x := by
    show exp (2 * (log x / 2)) = x
    rw [mul_div_cancel₀ _ (two_ne_zero), exp_log hx0]
  have e1 : exp (2 * b 1) = y := by
    show exp (2 * (log y / 2)) = y
    rw [mul_div_cancel₀ _ (two_ne_zero), exp_log hy0]
  have e2 : exp (2 * b 2) = z := by
    show exp (2 * (log z / 2)) = z
    rw [mul_div_cancel₀ _ (two_ne_zero), exp_log hz0]
  have eV : exp (-(2 * (b 0 + b 1 + b 2))) = 1 / (x * y * z) := by
    rw [exp_neg, show 2 * (b 0 + b 1 + b 2) = 2 * b 0 + 2 * b 1 + 2 * b 2 by ring, exp_add, exp_add, e0, e1, e2, one_div]
  have a1 : (1 : ℝ) + t ≠ 0 := by linarith
  have a2 : (1 : ℝ) - t ≠ 0 := ht1.ne'
  have a3 : (3 : ℝ) - t ≠ 0 := ht3.ne'
  have a4 : (3 : ℝ) + t ≠ 0 := by linarith
  have a5 : (9 : ℝ) - t ^ 2 ≠ 0 := h9.ne'
  have a6 : z ≠ 0 := hz0.ne'
  have p0 : push b 0 = (1 + t) / (2 * Δ) := by
    rw [push_eq, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, e0, e1, e2, eV, hd, hx, hy]
    rw [show (9 : ℝ) - t ^ 2 = (3 - t) * (3 + t) by ring]
    field_simp; ring
  have p1 : push b 1 = (1 - t) / (2 * Δ) := by
    rw [push_eq, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, e0, e1, e2, eV, hd, hx, hy]
    rw [show (9 : ℝ) - t ^ 2 = (3 - t) * (3 + t) by ring]
    field_simp; ring
  have p2 : push b 2 = 0 := by
    rw [push_eq, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, e0, e1, e2]
    have : (x - y) ^ 2 + 2 * z * (x + y) - 3 * z ^ 2 = 0 := by rw [hx, hy]; ring
    rw [this]; ring
  have hs := push_sum b 0
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, p0, p1, p2] at hs
  refine ⟨?_, p0, p1, p2⟩
  have e : (1 + t) / (2 * Δ) + (1 - t) / (2 * Δ) + 0 = 1 / Δ := by field_simp; ring
  rw [e] at hs
  rw [show (2 : ℝ) / Δ = 2 * (1 / Δ) by ring]; linarith

/-- **On the middle axis no floor holds for all universes.** -/
theorem no_middle_floor {Δ : ℝ} (hΔ : 0 < Δ) {c : ℝ} (hc : 0 < c) : ∃ b : Fin 3 → ℝ,
    b 0 ≤ b 1 ∧ b 1 < b 2 ∧ sliceR b = 2 / Δ ∧ push b 2 ≤ 0 ∧ 0 < push b 1 ∧ push b 1 < c := by
  set e := min (Δ * c) 1 with he
  have he0 : 0 < e := lt_min (by positivity) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  obtain ⟨b, h1, h2, h3, -, h5, h6⟩ := marginal_ends hΔ (t := 1 - e) (by linarith) (by linarith)
  refine ⟨b, h1, h2, h3, h6.le, ?_, ?_⟩
  · rw [h5]
    exact div_pos (by linarith) (by positivity)
  · rw [h5, div_lt_iff₀ (by positivity)]
    have := min_le_left (Δ * c) 1
    have : 0 < Δ * c := by positivity
    linarith

/-! ## 4. The contraction in the shape of `WordLossContraction` -/

/-- A positive loss that decays faster than `κ^n` contracts by `κ` at arbitrarily late steps. -/
theorem late_step {D : ℕ → ℝ} {C r κ : ℝ} (hD : ∀ n, 0 < D n) (hr : 0 ≤ r) (hrκ : r < κ) (h : ∀ᶠ n in atTop, D n ≤ C * r ^ n) (N : ℕ) :
    ∃ m, N ≤ m ∧ D (m + 1) ≤ κ * D m := by
  by_contra hn
  push Not at hn
  have hκ : 0 < κ := hr.trans_lt hrκ
  have h1 : ∀ n, κ ^ n * D N ≤ D (N + n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := hn (N + n) (Nat.le_add_right _ _)
      calc κ ^ (n + 1) * D N = κ * (κ ^ n * D N) := by ring
        _ ≤ κ * D (N + n) := mul_le_mul_of_nonneg_left ih hκ.le
        _ ≤ D (N + (n + 1)) := h2.le
  have h3 : Tendsto (fun n : ℕ => C * r ^ N * (r / κ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hκ.le) ((div_lt_one hκ).2 hrκ)).const_mul (C * r ^ N)
  have h4 : ∀ᶠ n : ℕ in atTop, D (N + n) ≤ C * r ^ (N + n) :=
    (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id).eventually h
  obtain ⟨n, h5, h6⟩ := (h4.and (h3.eventually (gt_mem_nhds (hD N)))).exists
  have h7 := (h1 n).trans h5
  have hkn : 0 < κ ^ n := pow_pos hκ n
  have h8 : C * r ^ (N + n) = κ ^ n * (C * r ^ N * (r / κ) ^ n) := by
    rw [pow_add, div_pow]; field_simp
  rw [h8] at h7
  exact absurd (le_of_mul_le_mul_left h7 hkn) (not_le.2 h6)

/-- **The word contraction holds for the pause, on the shortest axis, with one step and one factor for all universes**: the step is `√Δ`, the
factor `9/10`. -/
theorem Motion.word_contraction {Δ : ℝ} {b k : Fin 3 → ℝ → ℝ} (hΔ : 0 < Δ) (h : Motion Δ b k) {B : Fin 3 → ℝ}
    (hb : ∀ i, Tendsto (b i) atTop (𝓝 (B i))) : ∃ j, (∀ i, B j ≤ B i) ∧ ∀ N : ℕ, ∃ m, N ≤ m ∧
      1 - tanh (√Δ * k j (((m + 1 : ℕ) : ℝ) * √Δ)) ^ 2 ≤ 9 / 10 * (1 - tanh (√Δ * k j ((m : ℝ) * √Δ)) ^ 2) := by
  have hsq : 0 < √Δ := sqrt_pos.2 hΔ
  have hs2 : √Δ * √Δ = Δ := mul_self_sqrt hΔ.le
  obtain ⟨hR, l, -, hl, hlt⟩ := pause_forever hΔ h hb
  obtain ⟨j, hj⟩ := Finite.exists_min B
  have n1 : l + 1 ≠ l := by fin_cases l <;> decide
  have hjl : j ≠ l := fun e => absurd (hlt _ n1).1 (not_lt.2 (e ▸ hj (l + 1)))
  obtain ⟨m, hjm, hml⟩ : ∃ m : Fin 3, j ≠ m ∧ m ≠ l := by
    clear hj hl hlt n1; revert j l; decide
  have hf := shortest_floor hR hjm hjl hml (hj m) (hlt m hml).1.le hl
  have hp : 0 < 1 * push B j := by
    have : 0 < 1 / (2 * Δ) := by positivity
    linarith
  refine ⟨j, hj, fun N => ?_⟩
  have hlin := h.linear hΔ hb hp
  have hr : exp (-(1 / 4) : ℝ) < 9 / 10 := by
    have h1 : (10 : ℝ) / 9 < exp (1 / 4) := by have := add_one_lt_exp (x := (1 / 4 : ℝ)) (by norm_num); linarith
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    linarith
  refine late_step (D := fun n : ℕ => 1 - tanh (√Δ * k j ((n : ℝ) * √Δ)) ^ 2) (C := 4) (r := exp (-(1 / 4)))
    (fun n => by rw [one_sub_tanh_sq]; have := cosh_pos (√Δ * k j ((n : ℝ) * √Δ)); positivity) (exp_pos _).le hr ?_ N
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hsq).eventually hlin] with n hn
  have h2 : (n : ℝ) / 8 ≤ √Δ * k j ((n : ℝ) * √Δ) := by
    have h3 : 1 / (2 * Δ) / 4 * ((n : ℝ) * √Δ) ≤ k j ((n : ℝ) * √Δ) := by
      have : 1 / (2 * Δ) / 4 * ((n : ℝ) * √Δ) ≤ 1 * push B j / 4 * ((n : ℝ) * √Δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hsq.le
    have h5 : √Δ * (1 / (2 * Δ) / 4 * ((n : ℝ) * √Δ)) = n / 8 := by
      rw [show √Δ * (1 / (2 * Δ) / 4 * ((n : ℝ) * √Δ)) = 1 / (2 * Δ) / 4 * n * (√Δ * √Δ) by ring, hs2]
      field_simp; norm_num; ring
    linarith
  show 1 - tanh (√Δ * k j ((n : ℝ) * √Δ)) ^ 2 ≤ 4 * exp (-(1 / 4)) ^ n
  rw [one_sub_tanh_sq]
  set x := √Δ * k j ((n : ℝ) * √Δ) with hx
  have h6 : exp ((n : ℝ) / 8) / 2 ≤ cosh x := by
    rw [cosh_eq]
    have := exp_le_exp.2 h2
    have := exp_pos (-x)
    linarith
  have h7 : exp (-(1 / 4) : ℝ) ^ n = 1 / exp ((n : ℝ) / 8) ^ 2 := by
    rw [← exp_nat_mul, ← exp_nat_mul, eq_div_iff (exp_pos _).ne', ← exp_add,
      show (n : ℝ) * -(1 / 4) + ((2 : ℕ) : ℝ) * ((n : ℝ) / 8) = 0 by push_cast; ring, exp_zero]
  rw [h7]
  calc 1 / cosh x ^ 2 ≤ 1 / (exp ((n : ℝ) / 8) / 2) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h6 2)
    _ = 4 * (1 / exp ((n : ℝ) / 8) ^ 2) := by field_simp; norm_num

/-! ## 5. A state against the vacuum -/

/-- A state of energy `E` against the vacuum: the pair `1, e^(−Et)` has the velocity `tanh(Et/2)`, and its dilated time is `π/E`. -/
theorem pair_ownTime {E : ℝ} (hE : 0 < E) :
    (∀ t, YangMills.SurfaceGravity.velocity 1 (exp (-(E * t))) = tanh (E / 2 * t)) ∧ Tendsto (ownTime (E / 2)) atTop (𝓝 (π / E)) := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [← YangMills.SurfaceGravity.tanh_half]; congr 1; ring
  · have := ownTime_tendsto (half_pos hE)
    rwa [mul_div_cancel₀ _ (two_ne_zero)] at this

/-- **A gap is one bound on the dilated time of all states.** -/
theorem gap_iff_time {ι : Type*} {E : ι → ℝ} (hE : ∀ i, 0 < E i) : (∃ m > 0, ∀ i, m ≤ E i) ↔ ∃ T > 0, ∀ i, π / E i ≤ T := by
  have hπ := pi_pos
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨π / m, by positivity, fun i => div_le_div_of_nonneg_left hπ.le hm (h i)⟩
  · rintro ⟨T, hT, h⟩
    exact ⟨π / T, by positivity, fun i => (div_le_comm₀ (hE i) hT).1 (h i)⟩

end RH.RapidityPause
