import Vendor.Whole.Dec26.DiracTwistor.GammaMatrices

/-!
# How a weak field mixes Dirac's filled sea with the empty states

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics.

Tom, 2026-12-29: "prove the one-loop running so it's not put in".

**What the tree had**, used here by name: Dirac's matrices `gam` with Clifford's relations (`RH.DiracTwistor.gam`, `gam_clifford`).

* `ham m p = γ⁰(m + Σ pᵢ γⁱ)`, Dirac's energy for the momentum `p`. **`ham_ham`**: `H(p) H(p') + H(p') H(p) = 2(m² + p·p')`; so `H(p)² = m² + p²` and the energies are `±E`, `E = √(m² + p²)`.
* `sea m p = ½(1 − H/E)` picks the two states of energy `−E`, which are full, and `free m p = ½(1 + H/E)` the two of energy `E`, which are empty; `sea_idem`, `free_idem`.
* **`mixing`**: the full states at `p` and the empty ones at `p'` overlap by `tr (free p' · sea p) = 1 − (m² + p·p')/(E E')`. `no_mixing`: at `p' = p` not at all.
* **`two_level`**, **`lowering`**: a full state of energy `−E` and an empty one of energy `E'` that a field mixes by `v` push each other apart; the full one goes down by `v²/(E + E')` to the first order in `v²`.

So a weak electric field with the wave vector `q` lowers the sea by a sum over the momenta of `mixing/(E + E')`: the sum of `SeaSum.lean`. That the energy of the whole sea is that sum, and not only the energy of one pair, is `box_sea` in `SeaBox.lean`.

**Triviality check.** `mixing` is a trace of Clifford matrices and `lowering` is a square root; both are in every book. They are proved so that nothing but Dirac's matrices and the filled sea goes into the running.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Matrix Real Filter Topology RH.DiracTwistor

/-- Dirac's energy operator for the momentum `p`. -/
def ham (m : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  gam 0 * ((m : ℂ) • 1 + ((p 0 : ℂ) • gam 1 + (p 1 : ℂ) • gam 2 + (p 2 : ℂ) • gam 3))

/-- `p · p'`. -/
def dot (p p' : Fin 3 → ℝ) : ℝ := p 0 * p' 0 + p 1 * p' 1 + p 2 * p' 2

/-- The energy. -/
def energy (m : ℝ) (p : Fin 3 → ℝ) : ℝ := √(m ^ 2 + dot p p)

theorem dot_self_nonneg (p : Fin 3 → ℝ) : 0 ≤ dot p p := by
  unfold dot; nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1), mul_self_nonneg (p 2)]

theorem energy_pos {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : 0 < energy m p := sqrt_pos.2 (by have := dot_self_nonneg p; positivity)

theorem energy_sq (m : ℝ) (p : Fin 3 → ℝ) : energy m p ^ 2 = m ^ 2 + dot p p := sq_sqrt (by have := dot_self_nonneg p; positivity)

/-- Entry by entry. -/
theorem ham_eq (m : ℝ) (p : Fin 3 → ℝ) : ham m p =
    !![-(p 2 : ℂ), -(p 0 : ℂ) + p 1 * Complex.I, (m : ℂ), 0; -(p 0 : ℂ) - p 1 * Complex.I, (p 2 : ℂ), 0, (m : ℂ);
      (m : ℂ), 0, (p 2 : ℂ), (p 0 : ℂ) - p 1 * Complex.I; 0, (m : ℂ), (p 0 : ℂ) + p 1 * Complex.I, -(p 2 : ℂ)] := by
  ext i j
  simp only [ham, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [gam] <;> ring

/-- **Dirac's operators at two momenta.** -/
theorem ham_ham (m : ℝ) (p p' : Fin 3 → ℝ) : ham m p * ham m p' + ham m p' * ham m p = ((2 * (m ^ 2 + dot p p') : ℝ) : ℂ) • 1 := by
  rw [ham_eq, ham_eq]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, dot]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> (try ring)

theorem ham_sq (m : ℝ) (p : Fin 3 → ℝ) : ham m p * ham m p = ((energy m p ^ 2 : ℝ) : ℂ) • 1 := by
  have h := ham_ham m p p
  rw [← two_smul ℂ (ham m p * ham m p)] at h
  have h3 : ham m p * ham m p = (1 / 2 : ℂ) • ((2 : ℂ) • (ham m p * ham m p)) := by rw [smul_smul]; norm_num
  rw [h3, h, smul_smul, energy_sq]
  congr 1; push_cast; ring

theorem ham_trace (m : ℝ) (p : Fin 3 → ℝ) : (ham m p).trace = 0 := by
  rw [ham_eq, Matrix.trace, Fin.sum_univ_four]; simp

theorem ham_ham_trace (m : ℝ) (p p' : Fin 3 → ℝ) : (ham m p' * ham m p).trace = ((4 * (m ^ 2 + dot p p') : ℝ) : ℂ) := by
  have h := congrArg Matrix.trace (ham_ham m p p')
  rw [trace_add, trace_mul_comm (ham m p) (ham m p'), trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h
  have h2 : (ham m p' * ham m p).trace = (((2 * (m ^ 2 + dot p p') : ℝ) : ℂ) * ((4 : ℕ) : ℂ)) / 2 := by rw [← h]; ring
  rw [h2]; push_cast; ring

/-- The two full states of energy `−E`. -/
def sea (m : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (1 - ((energy m p)⁻¹ : ℂ) • ham m p)

/-- The two empty states of energy `E`. -/
def free (m : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (1 + ((energy m p)⁻¹ : ℂ) • ham m p)

theorem unit_sq {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : (((energy m p)⁻¹ : ℂ) • ham m p) * (((energy m p)⁻¹ : ℂ) • ham m p) = 1 := by
  have h : (energy m p : ℂ) ≠ 0 := by exact_mod_cast (energy_pos hm p).ne'
  rw [smul_mul_smul_comm, ham_sq, smul_smul]
  have : (energy m p : ℂ)⁻¹ * (energy m p : ℂ)⁻¹ * ((energy m p ^ 2 : ℝ) : ℂ) = 1 := by push_cast; field_simp
  rw [this, one_smul]

theorem sea_idem {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : sea m p * sea m p = sea m p := by
  have h := unit_sq hm p
  rw [sea]
  set U := ((energy m p)⁻¹ : ℂ) • ham m p
  rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, h, one_mul, mul_one, one_mul, show (1 - U - (U - 1) : Matrix (Fin 4) (Fin 4) ℂ) = (2 : ℂ) • (1 - U) by rw [two_smul]; abel, smul_smul]
  norm_num

theorem free_idem {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : free m p * free m p = free m p := by
  have h := unit_sq hm p
  rw [free]
  set U := ((energy m p)⁻¹ : ℂ) • ham m p
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h, one_mul, mul_one, one_mul, show (1 + U + (U + 1) : Matrix (Fin 4) (Fin 4) ℂ) = (2 : ℂ) • (1 + U) by rw [two_smul]; abel, smul_smul]
  norm_num

/-- **How much the full states at `p` and the empty states at `p'` overlap.** -/
theorem mixing (m : ℝ) (p p' : Fin 3 → ℝ) : (free m p' * sea m p).trace = ((1 - (m ^ 2 + dot p p') / (energy m p * energy m p') : ℝ) : ℂ) := by
  rw [free, sea, smul_mul_smul_comm, trace_smul, add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, ham_trace, ham_trace,
    ham_ham_trace, trace_one, Fintype.card_fin]
  push_cast
  simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub, mul_inv, div_eq_mul_inv]
  ring

/-- With no change of momentum there is no overlap. -/
theorem no_mixing {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) : (free m p * sea m p).trace = 0 := by
  rw [mixing, ← energy_sq, ← pow_two, div_self (pow_pos (energy_pos hm p) 2).ne', sub_self, Complex.ofReal_zero]

/-! ## A full and an empty state, mixed -/

/-- The lower energy of a full state at `−E` and an empty one at `E'`, mixed by `v`. -/
def lower (E E' v : ℝ) : ℝ := ((E' - E) - √((E + E') ^ 2 + 4 * v ^ 2)) / 2

/-- It is an energy of the pair. -/
theorem two_level (E E' v : ℝ) : (!![-E, v; v, E'] - lower E E' v • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  have h := sq_sqrt (show 0 ≤ (E + E') ^ 2 + 4 * v ^ 2 by positivity)
  rw [det_fin_two]
  simp [lower]
  linear_combination h / 4

/-- **The full state goes down by `v²/(E + E')`**, to the first order in `v²`. -/
theorem lowering {E E' : ℝ} (hE : 0 < E) (hE' : 0 < E') : Tendsto (fun v => (-E - lower E E' v) / v ^ 2) (𝓝[≠] 0) (𝓝 (1 / (E + E'))) := by
  have hs : 0 < E + E' := by linarith
  have hc : Tendsto (fun v : ℝ => 2 / (√((E + E') ^ 2 + 4 * v ^ 2) + (E + E'))) (𝓝[≠] 0) (𝓝 (1 / (E + E'))) := by
    have h : ContinuousAt (fun v : ℝ => 2 / (√((E + E') ^ 2 + 4 * v ^ 2) + (E + E'))) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      positivity
    have h2 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h2.trans (le_of_eq ?_)
    congr 1
    rw [zero_pow two_ne_zero, mul_zero, add_zero, sqrt_sq hs.le]; field_simp; norm_num
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv : v ≠ 0 := hv
  have h := sq_sqrt (show 0 ≤ (E + E') ^ 2 + 4 * v ^ 2 by positivity)
  have hp : √((E + E') ^ 2 + 4 * v ^ 2) + (E + E') ≠ 0 := by positivity
  rw [lower, div_eq_div_iff hp (pow_ne_zero 2 hv)]
  linear_combination (-1 / 2 : ℝ) * h

end RH.SpinSlip

end
