import Vendor.Whole.Dec31.OneLoop.NetworkMass
import Vendor.Whole.Dec28.TwistedTime.ComplexTime

/-!
# The universe's potential is the transfer matrix's characteristic polynomial

Tom, 2027-01-01: "what about how the universe comes to be geometrically", "Prove it".

Boyle and Turok's universe is `a'² = a⁴ − K a² + 1` in conformal time (`RH.TwistedTime.IsAeon`); over complex time its scale factor lives on a
torus, and gluing the two sheets `a`, `−a` twists the torus exactly when `K² < 4` (`RH.TwistedTime.twisted_iff`), the universe that never turns;
ordinary time alone swaps the sheets exactly when `K > 2` (`swap_real_iff`), the universe that recollapses. With `y = a²`:

* **`potential_det`**: `a⁴ − K a² + 1 = det(a² − T_K)`, `T_K = [[K, −1], [1, 0]]`, OneLoop's transfer matrix. The squares of the turning points
  are its eigenvalues.
* **`roots_on_circle`**, `root_off_circle`: for `K² < 4` they lie on the unit circle; for `K² > 4` one is real and off it.
* **`twisted_iff_circle`**, **`twisted_iff_rotation`**: the time torus is twisted exactly when the turning points lie on the unit circle, exactly
  when `T_K` is a rotation, `K = 2 cos θ`, `tr T_Kⁿ = 2 cos nθ`.
* **`recollapse_iff_boost`**: ordinary time swaps the sheets exactly when `T_K` is a boost, `K = y + y⁻¹`, `y > 1`, `tr T_Kⁿ = yⁿ + y⁻ⁿ`.
* `static_is_edge`: Einstein's static universe `K = 2` is `(a² − 1)²`, the massless edge `tr T₂ᵗ − 2 = 0`.
* `mode_universe`: Ihara's factor `q u² − λu + 1` of a mode `λ` is the potential at `K = λ/√q`, `y = √q u`.
* **`modes_are_twisted_universes`**: at every odd prime level each photon-free mode of the supersingular 2-isogeny network has `K² ≤ 4`
  (`RH.FltInputs.Levels.flt_site_sq_le_four`), and off `K² = 4` every aeon of that curvature with a swap is twisted. **`photon_recollapses`**:
  the photon `λ = 3` has `K = 3/√2 > 2`, a universe that recollapses.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Propagator

open Matrix RH.TwistedTime

open scoped ComplexConjugate

/-! ## The potential and the transfer matrix -/

/-- **The potential is the transfer matrix's characteristic polynomial**: `det(a² − T_K) = a⁴ − K a² + 1`. -/
theorem potential_det {R : Type*} [CommRing R] (K a : R) :
    ((a ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) - RH.OneLoop.Tm K).det = a ^ 4 - K * a ^ 2 + 1 := by
  unfold RH.OneLoop.Tm
  rw [det_fin_two]
  simp
  ring

/-- For `K² < 4` the eigenvalues of `T_K` lie on the unit circle. -/
theorem roots_on_circle {K : ℝ} (hK : K ^ 2 < 4) {y : ℂ} (hy : y ^ 2 - K * y + 1 = 0) : Complex.normSq y = 1 := by
  have hc : (conj y) ^ 2 - K * conj y + 1 = 0 := by
    have := congrArg conj hy
    simpa [map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal] using this
  have h : (y - conj y) * (y + conj y - K) = 0 := by linear_combination hy - hc
  rcases mul_eq_zero.1 h with h1 | h1
  · have hr : ((y.re : ℝ) : ℂ) = y := Complex.conj_eq_iff_re.1 (sub_eq_zero.1 h1).symm
    rw [← hr] at hy
    have hy' : y.re ^ 2 - K * y.re + 1 = 0 := by exact_mod_cast hy
    nlinarith [sq_nonneg (2 * y.re - K)]
  · have h2 : y * conj y = 1 := by linear_combination -hy + y * h1
    rw [Complex.mul_conj] at h2
    exact_mod_cast h2

/-- For `K² > 4` one eigenvalue is real and off the unit circle. -/
theorem root_off_circle {K : ℝ} (hK : 4 < K ^ 2) : ∃ y : ℝ, y ^ 2 - K * y + 1 = 0 ∧ y ^ 2 ≠ 1 := by
  have hD : 0 ≤ K ^ 2 - 4 := by linarith
  refine ⟨(K + √(K ^ 2 - 4)) / 2, ?_, ?_⟩
  · have := Real.sq_sqrt hD
    nlinarith
  · intro h
    have hs := Real.sq_sqrt hD
    set y := (K + √(K ^ 2 - 4)) / 2 with hy
    have h' : y ^ 2 - K * y + 1 = 0 := by rw [hy]; nlinarith
    have h1 : K * y = 2 := by linarith
    have h2 : (K * y) ^ 2 = K ^ 2 * y ^ 2 := by ring
    rw [h1, h] at h2
    linarith

/-- `K² < 4` is a rotation: `K = 2 cos θ` with `sin θ ≠ 0`. -/
theorem lt_four_iff_rotation (K : ℝ) : K ^ 2 < 4 ↔ ∃ θ : ℝ, K = 2 * Real.cos θ ∧ Real.sin θ ≠ 0 := by
  constructor
  · intro h
    have h1 : -1 ≤ K / 2 := by nlinarith
    have h2 : K / 2 ≤ 1 := by nlinarith
    refine ⟨Real.arccos (K / 2), by rw [Real.cos_arccos h1 h2]; ring, ?_⟩
    rw [Real.sin_arccos]
    exact (Real.sqrt_pos.2 (by nlinarith)).ne'
  · rintro ⟨θ, rfl, hs⟩
    have := Real.sin_sq_add_cos_sq θ
    have : 0 < Real.sin θ ^ 2 := by positivity
    nlinarith

/-- `K > 2` is a boost: `K = y + y⁻¹` with `y > 1`. -/
theorem gt_two_iff_boost (K : ℝ) : 2 < K ↔ ∃ y : ℝ, 1 < y ∧ K = y + y⁻¹ := by
  constructor
  · intro h
    have hD : 0 ≤ K ^ 2 - 4 := by nlinarith
    set s := √(K ^ 2 - 4) with hs
    have hs2 : s ^ 2 = K ^ 2 - 4 := Real.sq_sqrt hD
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    refine ⟨(K + s) / 2, by linarith, ?_⟩
    have hy : (K + s) / 2 ≠ 0 := by intro h'; linarith
    have hinv : ((K + s) / 2)⁻¹ = (K - s) / 2 := inv_eq_of_mul_eq_one_right (by linear_combination (-1 / 4 : ℝ) * hs2)
    rw [hinv]; ring
  · rintro ⟨y, hy, rfl⟩
    have h0 : 0 < y := by linarith
    have : y + y⁻¹ - 2 = (y - 1) ^ 2 / y := by field_simp; ring
    have : 0 < (y - 1) ^ 2 / y := div_pos (by nlinarith) h0
    linarith

/-! ## The universe -/

variable {a : ℂ → ℂ}

/-- **The time torus is twisted exactly when the squares of the turning points lie on the unit circle.** -/
theorem twisted_iff_circle {K : ℝ} (ha : IsAeon K a) (hs : ∃ s, Shift a (-1) s) (hK : K ^ 2 ≠ 4) :
    Twisted a ↔ ∀ y : ℂ, y ^ 2 - K * y + 1 = 0 → Complex.normSq y = 1 := by
  rw [IsAeon.twisted_iff ha hs hK]
  constructor
  · exact fun h y hy => roots_on_circle h hy
  · intro h
    by_contra hlt
    obtain ⟨y, hy, hy1⟩ := root_off_circle (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hK))
    have := h y (by exact_mod_cast hy)
    rw [Complex.normSq_ofReal] at this
    exact hy1 (by nlinarith)

/-- **The time torus is twisted exactly when the transfer matrix is a rotation.** -/
theorem twisted_iff_rotation {K : ℝ} (ha : IsAeon K a) (hs : ∃ s, Shift a (-1) s) (hK : K ^ 2 ≠ 4) :
    Twisted a ↔ ∃ θ : ℝ, K = 2 * Real.cos θ ∧ Real.sin θ ≠ 0 ∧ ∀ n : ℕ, (RH.OneLoop.Tm K ^ n).trace = 2 * Real.cos (n * θ) := by
  rw [IsAeon.twisted_iff ha hs hK, lt_four_iff_rotation]
  constructor
  · rintro ⟨θ, rfl, h⟩
    exact ⟨θ, rfl, h, RH.OneLoop.trace_rotation θ⟩
  · rintro ⟨θ, h1, h2, -⟩
    exact ⟨θ, h1, h2⟩

/-- **Ordinary time swaps the sheets exactly when the transfer matrix is a boost.** -/
theorem recollapse_iff_boost {K : ℝ} (ha : IsAeon K a) (hs : ∃ s, Shift a (-1) s) (hK : K ^ 2 ≠ 4) :
    (∃ t : ℝ, Shift a (-1) t) ↔ ∃ y : ℝ, 1 < y ∧ K = y + y⁻¹ ∧ ∀ n : ℕ, (RH.OneLoop.Tm K ^ n).trace = y ^ n + y⁻¹ ^ n := by
  rw [IsAeon.swap_real_iff ha hs hK, gt_two_iff_boost]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl, RH.OneLoop.trace_boost (by linarith)⟩
  · rintro ⟨y, h1, h2, -⟩
    exact ⟨y, h1, h2⟩

/-- Einstein's static universe is the massless edge. -/
theorem static_is_edge (x : ℝ) (t : ℕ) : x ^ 4 - 2 * x ^ 2 + 1 = (x ^ 2 - 1) ^ 2 ∧ (RH.OneLoop.Tm (2 : ℝ) ^ t).trace - 2 = 0 :=
  ⟨by ring, massless_edge t⟩

/-! ## The networks' modes are universes -/

/-- Ihara's factor of a mode `λ` is the potential at `K = λ/√q`, `y = √q u`. -/
theorem mode_universe {q : ℝ} (hq : 0 < q) (lam : ℝ) (u : ℂ) :
    (q : ℂ) * u ^ 2 - lam * u + 1 = 0 ↔ ((√q : ℝ) * u) ^ 2 - ((lam / √q : ℝ) : ℂ) * ((√q : ℝ) * u) + 1 = 0 := by
  have hs : (√q : ℝ) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hs2 : ((√q : ℝ) : ℂ) ^ 2 = q := by rw [← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  have e : ((√q : ℝ) * u) ^ 2 - ((lam / √q : ℝ) : ℂ) * ((√q : ℝ) * u) + 1 = (q : ℂ) * u ^ 2 - lam * u + 1 := by
    have hc : ((√q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
    rw [mul_pow, hs2]
    push_cast
    field_simp
  rw [e]

/-- **Every photon-free mode of every supersingular network is a universe that never turns.** At every odd prime level the mode `λ` has
`K = λ/√2` with `K² ≤ 4`, and off the static universe every aeon of that curvature with a swap has a twisted time torus. -/
theorem modes_are_twisted_universes (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (v : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ)
    (hv : ∀ a, ∑ b, (ModularCurve.ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2
      (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 2) (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 2) b a : ℝ) *
        v b = lam * v a)
    (hperp : ∑ a, v a / (ModularCurve.placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0) :
    (lam / √2) ^ 2 ≤ 4 ∧ ∀ b : ℂ → ℂ, IsAeon ((lam / √2 : ℝ) : ℂ) b → (∃ s, Shift b (-1) s) → (lam / √2) ^ 2 ≠ 4 → Twisted b := by
  have h := RH.FltInputs.Levels.flt_site_sq_le_four p hp hp2 A hA v lam hv hperp hne
  exact ⟨h, fun b hb hs hK => (IsAeon.twisted_iff hb hs hK).2 (lt_of_le_of_ne h hK)⟩

/-- **The photon is a universe that recollapses**: `λ = q + 1 = 3` at `q = 2` has `K = 3/√2 > 2`. -/
theorem photon_recollapses (hb : IsAeon ((3 / √2 : ℝ) : ℂ) a) (hs : ∃ s, Shift a (-1) s) : ∃ t : ℝ, Shift a (-1) t := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √2 := by positivity
  have hK : (3 / √2 : ℝ) ^ 2 = 9 / 2 := by rw [div_pow, h2]; norm_num
  have hgt : 2 < (3 / √2 : ℝ) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  exact (IsAeon.swap_real_iff hb hs (by rw [hK]; norm_num)).2 hgt

end RH.Propagator
