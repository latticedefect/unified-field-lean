import Vendor.Whole.Dec29.SpinSlip.SeaMixing

/-!
# The turn that takes a moving electron to the form at rest, and the rate of its proper time

Tom, 2026-12-30: "should be a focus here from the thesis mechanism to the mateh we have here on dirac". Second file of the folder.

**The thesis**, §10.3.2b: a photon has energy and no proper time; matter has a clock at rest, `dτ/dt = mc²/E`. There it is read off a wave packet. Here it is read off Dirac's operator.

**What the tree had**, used by name: Dirac's energy `RH.SpinSlip.ham m p = γ⁰(m + Σ pᵢγⁱ)` with `H² = m² + p²` (`ham_sq`), on the matrices `RH.DiracTwistor.gam`.

* **`proper_time`**: in every state of energy `E`, `E⟨γ⁰⟩ = m⟨1⟩`. **`velocity`**: `E⟨γ⁰γⁱ⟩ = pᵢ⟨1⟩`. **`rate_and_speed`**: so for `E ≠ 0`, `⟨γ⁰⟩² + Σ⟨γ⁰γⁱ⟩² = ⟨1⟩²`, and **`rate_is_proper_time`**: for `m ≥ 0`, `E > 0`, `⟨γ⁰⟩ = √(1 − v²) ⟨1⟩` with `v` the
  velocity: the rate of proper time.
* `massless_no_clock`: an electron without mass, in a state of definite energy other than zero, has `⟨γ⁰⟩ = 0`.
* **`turn_to_rest`**: with the momentum `k` along `n`, the turn with the generator `γ·n` by half the angle whose tangent is `k/m` takes `H` to `E γ⁰`, `E = √(m² + k²)` (Foldy and Wouthuysen's turn, 1950).
* `exists_state`: there are states of energy `√(m² + p²)` at every mass and momentum.

**Triviality check.** All of it is in the books. `proper_time` and `velocity` are one lemma, `mean_of_anticomm`: what `γ⁰` and `H` have in common is `m`, what `γ⁰γⁱ` and `H` have in common is `pᵢ`. The turn is not a boost: it keeps the energy, and
`E γ⁰` is the form of a body at rest whose mass is `E`. The means above are taken before the turn. For `E < 0` the mean of `γ⁰` is negative.
What is not here: the photon, which is not a spinor; in the thesis it is the mode of the 15 cells with `3 − λ = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.DiracTwistor RH.SpinSlip

/-! ## The turn to rest -/

/-- The spatial matrix along the direction `n`. -/
def along (n : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ := (n 0 : ℂ) • gam 1 + (n 1 : ℂ) • gam 2 + (n 2 : ℂ) • gam 3

theorem ham_along (m k : ℝ) (n : Fin 3 → ℝ) : ham m (k • n) = gam 0 * ((m : ℂ) • 1 + (k : ℂ) • along n) := by
  rw [ham, along]
  congr 2
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_add, smul_smul]

theorem along_sq {n : Fin 3 → ℝ} (hn : dot n n = 1) : along n * along n = -1 := by
  have h : ((n 0 : ℝ) : ℂ) * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by exact_mod_cast hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [along, gam, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> (try ring_nf) <;> linear_combination -h

theorem along_time (n : Fin 3 → ℝ) : along n * gam 0 = -(gam 0 * along n) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [along, gam, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The turn by `θ` with the generator `γ · n`. -/
def turn (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := (Real.cos θ : ℂ) • 1 + (Real.sin θ : ℂ) • along n

/-- With `G² = −1` the matrices `a + bG` multiply as complex numbers. -/
theorem cplx_mul {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : G * G = -1) (a b c d : ℂ) :
    (a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + b • G) * (c • 1 + d • G) = (a * c - b * d) • 1 + (a * d + b * c) • G := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hG, smul_neg]
  module

/-- **The electron brought to the form at rest.** With the mass `m > 0` and the momentum `k` along `n`, the turn by half the angle whose
tangent is `k/m` takes Dirac's energy to `√(m² + k²) γ⁰`, the form of a body at rest whose mass is the whole energy. -/
theorem turn_to_rest {m : ℝ} (hm : 0 < m) (k : ℝ) {n : Fin 3 → ℝ} (hn : dot n n = 1) :
    turn n (Real.arctan (k / m) / 2) * ham m (k • n) * turn n (-(Real.arctan (k / m) / 2)) =
      ((Real.sqrt (m ^ 2 + k ^ 2) : ℝ) : ℂ) • gam 0 := by
  set θ := Real.arctan (k / m) / 2 with hθ
  have hE : 0 < Real.sqrt (m ^ 2 + k ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr : Real.sqrt (1 + (k / m) ^ 2) = Real.sqrt (m ^ 2 + k ^ 2) / m := by
    rw [show 1 + (k / m) ^ 2 = (m ^ 2 + k ^ 2) / m ^ 2 by field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hm.le]
  have hc : Real.cos (2 * θ) * Real.sqrt (m ^ 2 + k ^ 2) = m := by
    rw [hθ, mul_div_cancel₀ _ two_ne_zero, Real.cos_arctan, hr]; field_simp
  have hs : Real.sin (2 * θ) * Real.sqrt (m ^ 2 + k ^ 2) = k := by
    rw [hθ, mul_div_cancel₀ _ two_ne_zero, Real.sin_arctan, hr]; field_simp
  have hsq : Real.sqrt (m ^ 2 + k ^ 2) ^ 2 = m ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  set E := Real.sqrt (m ^ 2 + k ^ 2)
  have hG := along_sq hn
  have ht := along_time n
  set G := along n
  -- in the turned frame: the part along `γ⁰` and the part along `γ⁰ G`
  have ha : m * Real.cos (2 * θ) + k * Real.sin (2 * θ) = E := by
    have : (m * Real.cos (2 * θ) + k * Real.sin (2 * θ)) * E = E * E := by
      calc _ = m * (Real.cos (2 * θ) * E) + k * (Real.sin (2 * θ) * E) := by ring
        _ = E * E := by rw [hc, hs, ← pow_two E, hsq]; ring
    exact mul_right_cancel₀ hE.ne' this
  have hb : k * Real.cos (2 * θ) - m * Real.sin (2 * θ) = 0 := by
    have : (k * Real.cos (2 * θ) - m * Real.sin (2 * θ)) * E = 0 := by
      calc _ = k * (Real.cos (2 * θ) * E) - m * (Real.sin (2 * θ) * E) := by ring
        _ = 0 := by rw [hc, hs]; ring
    exact (mul_eq_zero.1 this).resolve_right hE.ne'
  have expand : turn n θ * ham m (k • n) * turn n (-θ) =
      ((m * Real.cos (2 * θ) + k * Real.sin (2 * θ) : ℝ) : ℂ) • gam 0 + ((k * Real.cos (2 * θ) - m * Real.sin (2 * θ) : ℝ) : ℂ) • (gam 0 * G) := by
    rw [ham_along, turn, turn, Real.cos_neg, Real.sin_neg]
    have e1 : ((Real.cos θ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (Real.sin θ : ℂ) • G) * gam 0 =
        gam 0 * ((Real.cos θ : ℂ) • 1 - (Real.sin θ : ℂ) • G) := by
      rw [add_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, ht, one_mul, mul_smul_comm, mul_smul_comm, mul_one, smul_neg, sub_eq_add_neg]
    have e2 : ((m * Real.cos (2 * θ) + k * Real.sin (2 * θ) : ℝ) : ℂ) • gam 0 + ((k * Real.cos (2 * θ) - m * Real.sin (2 * θ) : ℝ) : ℂ) • (gam 0 * G) =
        gam 0 * (((m * Real.cos (2 * θ) + k * Real.sin (2 * θ) : ℝ) : ℂ) • 1 + ((k * Real.cos (2 * θ) - m * Real.sin (2 * θ) : ℝ) : ℂ) • G) := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    rw [← Matrix.mul_assoc, e1, e2, Matrix.mul_assoc, Matrix.mul_assoc]
    change gam 0 * (((Real.cos θ : ℂ) • 1 - (Real.sin θ : ℂ) • G) * (((m : ℂ) • 1 + (k : ℂ) • G) * ((Real.cos θ : ℂ) • 1 + ((-Real.sin θ : ℝ) : ℂ) • G))) = _
    congr 1
    rw [show ((Real.cos θ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Real.sin θ : ℂ) • G) = (Real.cos θ : ℂ) • 1 + (-(Real.sin θ : ℂ)) • G by
      rw [neg_smul, sub_eq_add_neg], cplx_mul hG, cplx_mul hG, Real.cos_two_mul', Real.sin_two_mul]
    congr 2 <;> push_cast <;> ring
  rw [expand, ha, hb]; simp

/-! ## Proper time -/

/-- `⟨O⟩` in the state `ψ`. -/
def mean (O : Matrix (Fin 4) (Fin 4) ℂ) (ψ : Fin 4 → ℂ) : ℂ := star ψ ⬝ᵥ (O *ᵥ ψ)

theorem ham_mass (m : ℝ) (p : Fin 3 → ℝ) : ham m p * gam 0 + gam 0 * ham m p = ((2 * m : ℝ) : ℂ) • 1 := by
  rw [ham_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gam] <;> ring

theorem ham_vel (m : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    ham m p * (gam 0 * gam i.succ) + gam 0 * gam i.succ * ham m p = ((2 * p i : ℝ) : ℂ) • 1 := by
  rw [ham_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [gam] <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> (try ring)

theorem ham_herm (m : ℝ) (p : Fin 3 → ℝ) : (ham m p)ᴴ = ham m p := by
  rw [ham_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring

/-- In a state of energy `E`, what an observable `O` and the energy have in common fixes the mean of `O`. -/
theorem mean_of_anticomm {H O : Matrix (Fin 4) (Fin 4) ℂ} {E c : ℝ} {ψ : Fin 4 → ℂ} (hH : Hᴴ = H) (h : H *ᵥ ψ = (E : ℂ) • ψ)
    (hc : H * O + O * H = ((2 * c : ℝ) : ℂ) • 1) : (E : ℂ) * mean O ψ = c * mean 1 ψ := by
  have h1 : mean (H * O) ψ = E * mean O ψ := by
    rw [mean, mean, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hH, ← Matrix.star_mulVec, h, star_smul, smul_dotProduct]
    simp
  have h2 : mean (O * H) ψ = E * mean O ψ := by
    rw [mean, mean, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h3 : mean (H * O) ψ + mean (O * H) ψ = ((2 * c : ℝ) : ℂ) * mean 1 ψ := by
    rw [mean, mean, mean, ← dotProduct_add, ← Matrix.add_mulVec, hc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h1, h2] at h3
  push_cast at h3
  linear_combination h3 / 2

/-- In a state of energy `E`, `E ⟨γ⁰⟩ = m ⟨1⟩`. -/
theorem proper_time {m E : ℝ} {p : Fin 3 → ℝ} {ψ : Fin 4 → ℂ} (h : ham m p *ᵥ ψ = (E : ℂ) • ψ) : (E : ℂ) * mean (gam 0) ψ = m * mean 1 ψ :=
  mean_of_anticomm (ham_herm m p) h (ham_mass m p)

/-- **The velocity is the mean of `γ⁰γⁱ`**: `E ⟨γ⁰γⁱ⟩ = p_i ⟨1⟩`. -/
theorem velocity {m E : ℝ} {p : Fin 3 → ℝ} {ψ : Fin 4 → ℂ} (h : ham m p *ᵥ ψ = (E : ℂ) • ψ) (i : Fin 3) :
    (E : ℂ) * mean (gam 0 * gam i.succ) ψ = p i * mean 1 ψ :=
  mean_of_anticomm (ham_herm m p) h (ham_vel m p i)

/-- There are such states, at every mass and momentum. -/
theorem exists_state (m : ℝ) (p : Fin 3 → ℝ) : ∃ ψ : Fin 4 → ℂ, ψ ≠ 0 ∧ ham m p *ᵥ ψ = ((energy m p : ℝ) : ℂ) • ψ := by
  set E := ((energy m p : ℝ) : ℂ) with hE
  have hsq : ham m p * ham m p = (E * E) • 1 := by rw [ham_sq, hE]; push_cast; rw [pow_two]
  by_cases h0 : ham m p + E • 1 = 0
  · have ht := congrArg Matrix.trace h0
    rw [Matrix.trace_add, ham_trace, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.trace_zero, zero_add, smul_eq_mul] at ht
    have hE0 : E = 0 := by simpa using ht
    rw [hE0, zero_smul, add_zero] at h0
    exact ⟨Pi.single 0 1, by simp, by rw [h0, hE0, Matrix.zero_mulVec, zero_smul]⟩
  · obtain ⟨j, hj⟩ : ∃ j, (ham m p + E • 1) *ᵥ Pi.single j 1 ≠ 0 := by
      by_contra hn
      push Not at hn
      apply h0
      ext a b
      have := congrFun (hn b) a
      simpa [Matrix.mulVec_single_one] using this
    refine ⟨_, hj, ?_⟩
    rw [Matrix.mulVec_mulVec, mul_add, hsq, mul_smul_comm, mul_one, ← Matrix.smul_mulVec, smul_add, smul_smul, add_comm]

/-- **An electron without mass has `⟨γ⁰⟩ = 0`**, in every state of definite energy but zero. -/
theorem massless_no_clock {E : ℝ} (hE : E ≠ 0) {p : Fin 3 → ℝ} {ψ : Fin 4 → ℂ} (h : ham 0 p *ᵥ ψ = (E : ℂ) • ψ) : mean (gam 0) ψ = 0 := by
  have h1 := proper_time h
  rw [Complex.ofReal_zero, zero_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hE)

theorem energy_of_state {m E : ℝ} {p : Fin 3 → ℝ} {ψ : Fin 4 → ℂ} (h : ham m p *ᵥ ψ = (E : ℂ) • ψ) (hψ : ψ ≠ 0) : E ^ 2 = m ^ 2 + dot p p := by
  have h2 : (ham m p * ham m p) *ᵥ ψ = ((E ^ 2 : ℝ) : ℂ) • ψ := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]; push_cast; rw [pow_two]
  rw [ham_sq, Matrix.smul_mulVec, Matrix.one_mulVec, energy_sq] at h2
  have h3 : (((m ^ 2 + dot p p : ℝ) : ℂ) - ((E ^ 2 : ℝ) : ℂ)) • ψ = 0 := by rw [sub_smul, h2, sub_self]
  have h4 := (smul_eq_zero.1 h3).resolve_right hψ
  exact_mod_cast (sub_eq_zero.1 h4).symm

/-- **The rate and the speed**: `⟨γ⁰⟩² + Σ ⟨γ⁰γⁱ⟩² = ⟨1⟩²` in every state of definite energy but zero. -/
theorem rate_and_speed {m E : ℝ} (hE : E ≠ 0) {p : Fin 3 → ℝ} {ψ : Fin 4 → ℂ} (h : ham m p *ᵥ ψ = (E : ℂ) • ψ) :
    mean (gam 0) ψ ^ 2 + ∑ i : Fin 3, mean (gam 0 * gam i.succ) ψ ^ 2 = mean 1 ψ ^ 2 := by
  by_cases hψ : ψ = 0
  · simp [hψ, mean]
  have hE' : (E : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hE)
  have h0 := proper_time h
  have hv := fun i => velocity h i
  have he : (E : ℂ) ^ 2 = (m : ℂ) ^ 2 + ((p 0 : ℂ) * p 0 + p 1 * p 1 + p 2 * p 2) := by exact_mod_cast energy_of_state h hψ
  apply mul_left_cancel₀ hE'
  rw [Fin.sum_univ_three]
  calc (E : ℂ) ^ 2 * (mean (gam 0) ψ ^ 2 + (mean (gam 0 * gam (0 : Fin 3).succ) ψ ^ 2 + mean (gam 0 * gam (1 : Fin 3).succ) ψ ^ 2 + mean (gam 0 * gam (2 : Fin 3).succ) ψ ^ 2))
      = (E * mean (gam 0) ψ) ^ 2 + ((E * mean (gam 0 * gam (0 : Fin 3).succ) ψ) ^ 2 + (E * mean (gam 0 * gam (1 : Fin 3).succ) ψ) ^ 2 +
          (E * mean (gam 0 * gam (2 : Fin 3).succ) ψ) ^ 2) := by ring
    _ = (E : ℂ) ^ 2 * mean 1 ψ ^ 2 := by rw [h0, hv 0, hv 1, hv 2, he]; ring

/-- **The mean of `γ⁰` is the rate of proper time**: `√(1 − v²)`, with `v = p/E` the mean of `γ⁰γⁱ` (`velocity`). For `m ≥ 0` and `E > 0`. -/
theorem rate_is_proper_time {m E : ℝ} (hm : 0 ≤ m) (hE : 0 < E) {p : Fin 3 → ℝ} {ψ : Fin 4 → ℂ} (h : ham m p *ᵥ ψ = (E : ℂ) • ψ) :
    (∀ i : Fin 3, mean (gam 0 * gam i.succ) ψ = ((p i / E : ℝ) : ℂ) * mean 1 ψ) ∧
      mean (gam 0) ψ = ((√(1 - ((p 0 / E) ^ 2 + (p 1 / E) ^ 2 + (p 2 / E) ^ 2)) : ℝ) : ℂ) * mean 1 ψ := by
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  refine ⟨fun i => ?_, ?_⟩
  · apply mul_left_cancel₀ hE'; rw [velocity h i]; push_cast; field_simp
  by_cases hψ : ψ = 0
  · simp [hψ, mean]
  have he := energy_of_state h hψ
  have hr : √(1 - ((p 0 / E) ^ 2 + (p 1 / E) ^ 2 + (p 2 / E) ^ 2)) = m / E := by
    rw [show 1 - ((p 0 / E) ^ 2 + (p 1 / E) ^ 2 + (p 2 / E) ^ 2) = (m / E) ^ 2 by
      field_simp; rw [he, dot]; ring, Real.sqrt_sq (by positivity)]
  rw [hr]; apply mul_left_cancel₀ hE'; rw [proper_time h]; push_cast; field_simp

end RH.ThesisDirac
