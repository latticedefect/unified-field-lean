import Vendor.Whole.Dec30.MeasurementFrobenius.Readout
import Vendor.Whole.Dec30.ThesisDirac.WayPhases
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Measurement is snapping to integers: the snap is a measurement exactly when the windings are whole numbers

Tom, 2027-01-01: "yeah we thought mesasurement was lattice snapping, dirac maxewell", "Prove it". The derivation chain
(`docs/DERIVATION_CHAIN_CLEAN.md` §3, "Measurement = snapping to integers"): the phase must be single-valued, `∮ dθ = 2πn`; collapse is the
lattice committing to one integer winding; decoherence is the environment forcing the snap; the Born weights are what is left on the diagonal.

**The snap.** Averaging a phase over the circle, `c(k) = (1/2π) ∫₀^{2π} e^{ikθ} dθ`:

* `snapCoeff_zero`, `snapCoeff_int`: `c(0) = 1`, `c(n) = 0` for every other integer. `snapCoeff_closed`: `c(k) = (e^{2πik} − 1)/(2πik)`.
* **`snapCoeff_norm_lt`**: for `k ≠ 0`, `|c(k)| = |sin πk|/|πk| < 1`. **`snapCoeff_mem_iff`**: `c(k) ∈ {0, 1}` exactly when `k` is an integer.

**The snap of a state.** With windings `w`, `snap w ρ = c(wᵢ − wⱼ) ρᵢⱼ`:

* `snap_diag`: the diagonal, the Born weights, is kept.
* **`snap_idem_iff`**: reading out twice is reading out once, for every state, exactly when every difference of windings is an integer.
* **`snap_of_int`**: then the snap keeps each winding's block and erases the coherence between windings: it commits to one integer.
* **`snap_blurs`**: at a non-integer difference the coherence is damped, `0 < |c| < 1`, and never erased: no measurement.

**The Frobenius readout and the vortex.**

* **`readout_z2`**: the tree's readout `ρ ↦ ½(ρ + WρW)` (`RH.MeasurementFrobenius.readout`) with `W = diag(±1)` keeps the blocks of equal sign and
  erases the rest: the snap averaged over `θ ∈ {0, π}`.
* **`dirac_snap`**: `e^{iΦ} = 1` exactly when `c(Φ/2π) ∈ {0, 1}`: a flux snaps exactly when it is a whole number of turns, Dirac's condition.
* **`vortex_of_unsnapped`**: a flux through a triangle of ways that does not snap cannot be gauged away (`RH.ThesisDirac.vortex_felt`).

**Speculative.** Reading the snap as the collapse is the derivation chain's interpretation; what is proved is the algebra of the channel.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Snap

open Complex Real

/-! ## The snap coefficient -/

/-- The average of the phase `e^{ikθ}` over the circle. -/
def snapCoeff (k : ℝ) : ℂ := (1 / (2 * π) : ℂ) * ∫ θ in (0 : ℝ)..2 * π, Complex.exp (k * θ * I)

theorem snapCoeff_zero : snapCoeff 0 = 1 := by
  unfold snapCoeff
  simp
  field_simp

/-- `c(k) = (e^{2πik} − 1)/(2πik)` for `k ≠ 0`. -/
theorem snapCoeff_closed {k : ℝ} (hk : k ≠ 0) :
    snapCoeff k = (Complex.exp (((2 * π * k : ℝ) : ℂ) * I) - 1) / (((2 * π * k : ℝ) : ℂ) * I) := by
  have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
  have e : (fun θ : ℝ => Complex.exp (k * θ * I)) = fun θ : ℝ => Complex.exp ((k * I) * θ) := by
    funext θ; ring_nf
  unfold snapCoeff
  rw [e, integral_exp_mul_complex hc]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  field_simp

/-- At a whole number `n ≠ 0` the snap erases: `c(n) = 0`. -/
theorem snapCoeff_int {n : ℤ} (hn : n ≠ 0) : snapCoeff n = 0 := by
  rw [snapCoeff_closed (by exact_mod_cast hn)]
  have : Complex.exp (((2 * π * n : ℝ) : ℂ) * I) = 1 := by
    rw [show (((2 * π * n : ℝ) : ℂ) * I) = n * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [this, sub_self, zero_div]

theorem norm_exp_sub_one (y : ℝ) : ‖Complex.exp (y * I) - 1‖ = 2 * |Real.sin (y / 2)| := by
  have e : Complex.exp (y * I) - 1 = Complex.exp ((y / 2 : ℝ) * I) * (2 * Real.sin (y / 2) * I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp ((y / 2 : ℝ) * I) * Complex.exp (-(y / 2 : ℝ) * I) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    have h2 : Complex.exp ((y / 2 : ℝ) * I) * Complex.exp ((y / 2 : ℝ) * I) = Complex.exp (y * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (-1 : ℂ) * h2 + h1 - (Complex.exp ((y / 2 : ℝ) * I) * (Complex.exp (-(y / 2 : ℝ) * I) - Complex.exp ((y / 2 : ℝ) * I))) * Complex.I_sq
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
  rw [Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- **Away from `0` the snap only blurs**: `|c(k)| = |sin πk|/|πk| < 1`. -/
theorem snapCoeff_norm_lt {k : ℝ} (hk : k ≠ 0) : ‖snapCoeff k‖ < 1 := by
  have hπk : π * k ≠ 0 := mul_ne_zero Real.pi_ne_zero hk
  rw [snapCoeff_closed hk, norm_div, norm_exp_sub_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [show 2 * π * k / 2 = π * k by ring, show 2 * π * k = 2 * (π * k) by ring, abs_mul, abs_two]
  have h := Real.abs_sin_lt_abs hπk
  have hpos : 0 < |π * k| := abs_pos.2 hπk
  rw [div_lt_one (by positivity)]
  linarith

/-- **The snap coefficient is `0` or `1` exactly at the whole numbers.** -/
theorem snapCoeff_mem_iff (k : ℝ) : (snapCoeff k = 0 ∨ snapCoeff k = 1) ↔ ∃ n : ℤ, k = n := by
  constructor
  · intro h
    by_cases hk : k = 0
    · exact ⟨0, by simp [hk]⟩
    rcases h with h | h
    · rw [snapCoeff_closed hk, div_eq_zero_iff, sub_eq_zero] at h
      rcases h with h | h
      · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
        refine ⟨n, ?_⟩
        have hn' : ((2 * π * k : ℝ) : ℂ) = n * (2 * π) := by
          have := congrArg (fun z => z / I) hn
          rw [mul_div_cancel_right₀ _ I_ne_zero, show (n : ℂ) * (2 * π * I) / I = n * (2 * π) by field_simp] at this
          exact this
        have hr : 2 * π * k = n * (2 * π) := by exact_mod_cast hn'
        have := Real.pi_pos
        nlinarith [hr]
      · exact absurd h (mul_ne_zero (by exact_mod_cast (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk)) I_ne_zero)
    · have := snapCoeff_norm_lt hk
      rw [h, norm_one] at this
      exact absurd this (lt_irrefl 1)
  · rintro ⟨n, rfl⟩
    by_cases hn : n = 0
    · right; simp [hn, snapCoeff_zero]
    · left; exact snapCoeff_int hn

/-! ## The snap of a state -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The snap of a state with windings `w`: each coherence `ρᵢⱼ` is multiplied by the average of `e^{i(wᵢ − wⱼ)θ}`. -/
def snap (w : ι → ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => snapCoeff (w i - w j) * ρ i j

/-- The Born weights are kept. -/
theorem snap_diag (w : ι → ℝ) (ρ : Matrix ι ι ℂ) (i : ι) : snap w ρ i i = ρ i i := by
  simp [snap, snapCoeff_zero]

/-- **The snap is a measurement exactly when the windings are whole numbers**: reading out twice is reading out once, for every state,
exactly when every difference of windings is an integer. -/
theorem snap_idem_iff (w : ι → ℝ) : (∀ ρ, snap w (snap w ρ) = snap w ρ) ↔ ∀ i j, ∃ n : ℤ, w i - w j = n := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun (h (Matrix.of fun a b => if a = i ∧ b = j then 1 else 0)) i) j
    simp only [snap, Matrix.of_apply, and_self, if_true, mul_one] at hij
    have : snapCoeff (w i - w j) * (snapCoeff (w i - w j) - 1) = 0 := by linear_combination hij
    rcases mul_eq_zero.1 this with h0 | h1
    · exact (snapCoeff_mem_iff _).1 (Or.inl h0)
    · exact (snapCoeff_mem_iff _).1 (Or.inr (sub_eq_zero.1 h1))
  · intro h ρ
    ext i j
    simp only [snap, Matrix.of_apply]
    rcases (snapCoeff_mem_iff (w i - w j)).2 (h i j) with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring

/-- **With whole windings the snap commits**: it keeps each winding's block and erases the coherence between windings. -/
theorem snap_of_int {w : ι → ℝ} (h : ∀ i j, ∃ n : ℤ, w i - w j = n) (ρ : Matrix ι ι ℂ) (i j : ι) :
    snap w ρ i j = if w i = w j then ρ i j else 0 := by
  simp only [snap, Matrix.of_apply]
  split_ifs with hw
  · rw [hw, sub_self, snapCoeff_zero, one_mul]
  · obtain ⟨n, hn⟩ := h i j
    have hn0 : n ≠ 0 := by rintro rfl; apply hw; simpa [sub_eq_zero] using hn
    rw [hn, snapCoeff_int hn0, zero_mul]

/-- **At a non-integer winding the snap only blurs**: the coherence is damped and never erased. -/
theorem snap_blurs {w : ι → ℝ} {i j : ι} (h : ¬ ∃ n : ℤ, w i - w j = n) :
    0 < ‖snapCoeff (w i - w j)‖ ∧ ‖snapCoeff (w i - w j)‖ < 1 := by
  have hk : w i - w j ≠ 0 := fun h0 => h ⟨0, by simp [h0]⟩
  refine ⟨norm_pos_iff.2 fun h0 => h ((snapCoeff_mem_iff _).1 (Or.inl h0)), snapCoeff_norm_lt hk⟩

/-! ## The Frobenius readout and the vortex -/

/-- **The tree's readout with a sign `W = diag(±1)` is the snap over `θ ∈ {0, π}`**: it keeps the blocks of equal sign and erases the rest. -/
theorem readout_z2 (b : ι → Bool) (ρ : Matrix ι ι ℚ) :
    RH.MeasurementFrobenius.readout (Matrix.diagonal fun i => if b i then -1 else 1) ρ = Matrix.of fun i j => if b i = b j then ρ i j else 0 := by
  ext i j
  simp only [RH.MeasurementFrobenius.readout, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply, smul_eq_mul]
  cases b i <;> cases b j <;> simp <;> ring

/-- **Dirac's condition is the snap**: `e^{iΦ} = 1` exactly when the snap coefficient of `Φ/2π` is `0` or `1`. -/
theorem dirac_snap (Φ : ℝ) : Complex.exp (Φ * I) = 1 ↔ (snapCoeff (Φ / (2 * π)) = 0 ∨ snapCoeff (Φ / (2 * π)) = 1) := by
  rw [snapCoeff_mem_iff, Complex.exp_eq_one_iff]
  have hπ : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : (Φ : ℂ) = n * (2 * π) := by
      have := congrArg (fun z => z / I) hn
      rw [mul_div_cancel_right₀ _ I_ne_zero, show (n : ℂ) * (2 * π * I) / I = n * (2 * π) by field_simp] at this
      exact this
    have h2 : Φ = n * (2 * π) := by exact_mod_cast h1
    rw [h2]; field_simp
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : Φ = n * (2 * π) := by rw [div_eq_iff hπ] at hn; exact hn
    rw [h2]; push_cast; ring

/-- **A flux that does not snap cannot be gauged away**: through a triangle of ways, if the snap coefficient of the flux over `2π` is neither `0`
nor `1`, no turning of the wave at the sites removes the phases (`RH.ThesisDirac.vortex_felt`). -/
theorem vortex_of_unsnapped {θ : ℝ} {a b : (Fin 4 → ℤ) → ℝ} {x y w : Fin 4 → ℤ} (h1 : y - x ∈ RH.ThesisDirac.ways)
    (h2 : w - y ∈ RH.ThesisDirac.ways) (h3 : x - w ∈ RH.ThesisDirac.ways)
    (hs : ¬ (snapCoeff (θ * RH.ThesisDirac.cut a b x y w / (2 * π)) = 0 ∨ snapCoeff (θ * RH.ThesisDirac.cut a b x y w / (2 * π)) = 1)) :
    ¬ ∃ g : (Fin 4 → ℤ) → ℝ, ∀ x, ∀ v ∈ RH.ThesisDirac.ways,
      RH.ThesisDirac.turnBy θ a b x (x + v) = Complex.exp ((g (x + v) - g x : ℝ) * Complex.I) := by
  refine RH.ThesisDirac.vortex_felt h1 h2 h3 fun n hn => hs ?_
  rw [snapCoeff_mem_iff]
  refine ⟨n, ?_⟩
  rw [hn]; field_simp

end RH.Snap
