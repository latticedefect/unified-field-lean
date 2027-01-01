import Vendor.Whole.Dec31.SpinningTop.CoupledRackets

/-!
# The partner stops the flip, nonlinearly: the energy–Casimir function

Tom, 2027-01-01: "we have the casimmir function".

`CoupledRackets.lean` proved that the partner stops the racket's flip for the linear motion, and left nonlinear stability open.
The tree has the two conserved quantities it needs: the gyrostat's energy with the rotor term (`gyrostat_energy`) and its
Casimir, the size of its spin (`gyrostat_casimir`).

Take the first racket in the field of the second, the gyrostat with rotor `h = k s` (the partner's `λ s'` written as `k s`),
spinning about the coupled axis at `L = (0, 0, s)`.

* **`lyapunov_conserved`**: the energy–Casimir function
  `V(L) = ½(r + k − p) L₁² + ½(r + k − q) L₂² + ½ k (L₃ − s)²`
  is conserved: `V = −E + ((r + k)/2) C − ½ k s²`, from the energy `E` and the Casimir `C`.
* **`casimir_stops_flip`**: past the threshold `k > p − r` (the partner's `λ s' > (p − r) s`, the threshold of
  `partner_stops_flip`), with `q ≤ p`, all three coefficients are positive, so at every time
  `L₁(t)² ≤ 2V(0)/(r + k − p)`, `L₂(t)² ≤ 2V(0)/(r + k − q)`, `(L₃(t) − s)² ≤ 2V(0)/k`.
* **`casimir_stable`**: Lyapunov stability: for every `ε > 0` there is `δ > 0` such that a start within `δ` of `(0, 0, s)` in each
  coordinate stays within `ε` in each coordinate for all time.
* **`racket_in_field_stable`**: for the coupled rackets with the partner held in its steady spin `s'` (`partner_on_axis`), with
  `s > 0` and `λ s' > (p − r) s`: the first racket's steady spin about its middle axis (`q < r < p`) is stable for the full
  nonlinear motion.

**What it teaches.** The flip is stopped for good, not only to first order: the partner's field turns the energy minus a multiple
of the Casimir into a positive definite function around the steady spin, and since both are conserved the racket can never leave
a small neighbourhood of its middle axis. Alone (`k = 0`) the coefficient `r − p` of `L₁²` is negative and no such function exists:
the flip.

**Not here.** Both rackets moving (the partner not held): the six-variable energy–Casimir function has the cross term
`λ u₃ v₃`, and its definiteness is not proved. The tree's other Casimir, `RH.Thesis.GraphCasimir.casimir s = s(1 − s)` of
`sl₂`, is not joined to the rigid body's `|L|²` of `so(3)`.

**Triviality check.** `lyapunov_conserved` is a linear combination of two conservation laws. The content is that the combination
is definite past the threshold, giving bounds for all time (`casimir_stops_flip`) and stability (`casimir_stable`); the threshold is
the linear one, and without the partner the function is indefinite.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinningTop.Qubit

open Real

variable {p q r : ℝ}

/-- The energy–Casimir function of the gyrostat about `(0, 0, s)`. -/
def lyap (p q r k s : ℝ) (L₁ L₂ L₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((r + k - p) * L₁ t ^ 2 + (r + k - q) * L₂ t ^ 2 + k * (L₃ t - s) ^ 2) / 2

/-- **The energy–Casimir function is conserved.** -/
theorem lyapunov_conserved {k s : ℝ} {L₁ L₂ L₃ : ℝ → ℝ} (hg : Gyrostat p q r (k * s) L₁ L₂ L₃) (t : ℝ) :
    lyap p q r k s L₁ L₂ L₃ t = lyap p q r k s L₁ L₂ L₃ 0 := by
  have hE := gyrostat_energy hg t
  have hC := gyrostat_casimir hg t
  unfold lyap
  linear_combination (-1 : ℝ) * hE + ((r + k) / 2) * hC

/-- **Past the threshold the racket stays near its middle axis for all time.** -/
theorem casimir_stops_flip {k s : ℝ} {L₁ L₂ L₃ : ℝ → ℝ} (hg : Gyrostat p q r (k * s) L₁ L₂ L₃)
    (hk : p - r < k) (hqp : q ≤ p) (hk0 : 0 < k) (t : ℝ) :
    (r + k - p) * L₁ t ^ 2 ≤ 2 * lyap p q r k s L₁ L₂ L₃ 0 ∧ (r + k - q) * L₂ t ^ 2 ≤ 2 * lyap p q r k s L₁ L₂ L₃ 0 ∧
      k * (L₃ t - s) ^ 2 ≤ 2 * lyap p q r k s L₁ L₂ L₃ 0 := by
  have hV := lyapunov_conserved hg t
  unfold lyap at hV ⊢
  have a1 : 0 ≤ (r + k - p) * L₁ t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a2 : 0 ≤ (r + k - q) * L₂ t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a3 : 0 ≤ k * (L₃ t - s) ^ 2 := mul_nonneg hk0.le (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Lyapunov stability of the steady spin in the partner's field.** -/
theorem casimir_stable {k s : ℝ} (hk : p - r < k) (hqp : q ≤ p) (hk0 : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {L₁ L₂ L₃ : ℝ → ℝ}, Gyrostat p q r (k * s) L₁ L₂ L₃ →
      |L₁ 0| < δ → |L₂ 0| < δ → |L₃ 0 - s| < δ → ∀ t, |L₁ t| < ε ∧ |L₂ t| < ε ∧ |L₃ t - s| < ε := by
  set a := r + k - p with ha
  set b := r + k - q with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have hab : a ≤ b := by rw [ha, hb]; linarith
  set m := min a k with hm
  have hm0 : 0 < m := lt_min ha0 hk0
  set M := b + k with hM
  have hM0 : 0 < M := by positivity
  refine ⟨ε * Real.sqrt (m / (3 * M)), by positivity, ?_⟩
  intro L₁ L₂ L₃ hg h1 h2 h3 t
  obtain ⟨c1, c2, c3⟩ := casimir_stops_flip hg hk hqp hk0 t
  set δ := ε * Real.sqrt (m / (3 * M)) with hδ
  have hδ2 : δ ^ 2 = ε ^ 2 * (m / (3 * M)) := by
    rw [hδ, mul_pow, Real.sq_sqrt (by positivity)]
  have s1 : L₁ 0 ^ 2 < δ ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  have s2 : L₂ 0 ^ 2 < δ ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
  have s3 : (L₃ 0 - s) ^ 2 < δ ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ h3 (abs_nonneg _) two_ne_zero
  have hV0 : 2 * lyap p q r k s L₁ L₂ L₃ 0 < ε ^ 2 * m := by
    unfold lyap
    rw [← ha, ← hb]
    have e1 : a * L₁ 0 ^ 2 ≤ b * L₁ 0 ^ 2 := mul_le_mul_of_nonneg_right hab (sq_nonneg _)
    have : b * L₁ 0 ^ 2 + b * L₂ 0 ^ 2 + k * (L₃ 0 - s) ^ 2 < M * δ ^ 2 + M * δ ^ 2 + M * δ ^ 2 := by
      have hbM : b ≤ M := by rw [hM]; linarith
      have hkM : k ≤ M := by rw [hM]; linarith
      nlinarith [mul_le_mul_of_nonneg_right hbM (sq_nonneg (L₁ 0)), mul_le_mul_of_nonneg_right hbM (sq_nonneg (L₂ 0)),
        mul_le_mul_of_nonneg_right hkM (sq_nonneg (L₃ 0 - s)), sq_nonneg (L₁ 0), sq_nonneg (L₂ 0), sq_nonneg (L₃ 0 - s)]
    have h3M : M * δ ^ 2 + M * δ ^ 2 + M * δ ^ 2 = ε ^ 2 * m := by
      rw [hδ2]; field_simp; ring
    linarith
  have hma : m ≤ a := min_le_left _ _
  have hmk : m ≤ k := min_le_right _ _
  have hmb : m ≤ b := le_trans hma hab
  have f1 : m * L₁ t ^ 2 < m * ε ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hma (sq_nonneg (L₁ t))]
  have f2 : m * L₂ t ^ 2 < m * ε ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hmb (sq_nonneg (L₂ t))]
  have f3 : m * (L₃ t - s) ^ 2 < m * ε ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hmk (sq_nonneg (L₃ t - s))]
  have g1 := lt_of_mul_lt_mul_left f1 hm0.le
  have g2 := lt_of_mul_lt_mul_left f2 hm0.le
  have g3 := lt_of_mul_lt_mul_left f3 hm0.le
  exact ⟨abs_lt_of_sq_lt_sq g1 hε.le, abs_lt_of_sq_lt_sq g2 hε.le, abs_lt_of_sq_lt_sq g3 hε.le⟩

/-- **The racket in the field of its partner is stable about its middle axis**, for the full nonlinear motion: the partner held
in its steady spin `s'`, `s > 0`, `λ s' > (p − r) s`, `q < r < p`. -/
theorem racket_in_field_stable {l s s' : ℝ} (hs : 0 < s) (hqr : q < r) (hrp : r < p) (hth : (p - r) * s < l * s')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {L₁ L₂ L₃ : ℝ → ℝ}, Gyrostat p q r (l * s') L₁ L₂ L₃ →
      |L₁ 0| < δ → |L₂ 0| < δ → |L₃ 0 - s| < δ → ∀ t, |L₁ t| < ε ∧ |L₂ t| < ε ∧ |L₃ t - s| < ε := by
  set k := l * s' / s with hk
  have hks : k * s = l * s' := by rw [hk]; field_simp
  have hk1 : p - r < k := by rw [hk, lt_div_iff₀ hs]; linarith
  have hk0 : 0 < k := by linarith
  obtain ⟨δ, hδ, h⟩ := casimir_stable (q := q) hk1 (by linarith) hk0 (s := s) hε
  exact ⟨δ, hδ, fun hg => h (by rw [hks]; exact hg)⟩

end RH.SpinningTop.Qubit
