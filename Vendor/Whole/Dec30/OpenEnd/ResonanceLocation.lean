import Vendor.Whole.Dec30.OpenEnd.Resonances167
import Vendor.Whole.Nov16.TurokLetter.TurokLetter167

/-!
# Opening a cell pushes every leaking resonance off the critical line, to `Re s < ½`; only dark modes stay on it

Tom, 2026-12-30: "okay next step", after "Where the resonances lie: count the 167 network's leaking resonances inside each circle".

Join 506 put the leaking resonances of the 167 network opened at a cell `c` at the roots of one secular equation
(`RH.OpenEnd.Resonances.leaking167`), with `D_op(u) = det((1 + qu²) − uB + (u − qu²)P_c)` (`RH.OpenEnd.Dop`), and left open where
those roots lie. Here, for any network whose step `B` is real and balanced for positive masses (`mᵢ Bᵢⱼ = mⱼ Bⱼᵢ`), at any `q > 0`:

* `form`: `⟨ψ, φ⟩ = Σ mᵢ ψ̄ᵢ φᵢ`; `form_B_real`: `⟨ψ, Bψ⟩` is real. **`null_quadratic`**: a null vector `ψ` of the opened matrix at `u`
  gives the real quadratic `q(N − M)u² − (β − M)u + N = 0`, `N = ⟨ψ, ψ⟩`, `M = m_c |ψ_c|²`, `β = ⟨ψ, Bψ⟩`.
* **`resonance_outside`**: every non-real zero `u` of `D_op` has a null vector with `q|u|² (N − M) = N`, so `q|u|² ≥ 1`: it lies on or
  outside the critical circle `|u| = 1/√q`, and on it exactly when its null vector vanishes at the opened cell (a dark mode).
* **`resonance_left_of_line`**: in `u = q^{−s}`, `q > 1`, every non-real resonance has `Re s ≤ ½`, with `Re s = ½` exactly for a dark mode.
* **`resonance_167`**: at 167 (`q = 2`, the masses `mass167`, the balance `RH.TurokLetter.massForm167_symm`), opened at any cell, every
  non-real resonance `u = 2^{−s}` has `Re s ≤ ½`, on the line only if dark there. The golden pair is dark at a flip-fixed cell
  (`RH.OpenEnd.At167.golden_dark`) and stays on the line; every other mode that touches the cell leaves it.

**What it teaches.** Opening a cell is a loss, and the loss has a side: every mode that touches the opened cell moves off the
critical line, and always to the same side, `Re s < ½`, `|u| > 1/√q`. The closed network's modes sit on the critical circle because
`N = M + (N − M)` with `M = 0`; the opened cell's weight `M` is what pushes them out. The numerics of join 506, that the resonances do
not line up on one circle, are this: each sits at its own radius `|u|² = N/(q(N − M))`, set by how much of its mode lies at the cell.

**Triviality check.** `null_quadratic` is the opened matrix read in its own null vector; `resonance_outside` is the product of the
two roots of a real quadratic. Not here: the real resonances (`u` real), which this does not place, and any statement about `ζ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.ResonanceLocation

open Matrix Complex RH.OpenEnd ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The mass-weighted form `⟨ψ, φ⟩ = Σ mᵢ ψ̄ᵢ φᵢ`. -/
def form (m : n → ℝ) (ψ φ : n → ℂ) : ℂ := ∑ i, (m i : ℂ) * conj (ψ i) * φ i

theorem form_add (m : n → ℝ) (ψ φ χ : n → ℂ) : form m ψ (φ + χ) = form m ψ φ + form m ψ χ := by
  unfold form
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem form_sub (m : n → ℝ) (ψ φ χ : n → ℂ) : form m ψ (φ - χ) = form m ψ φ - form m ψ χ := by
  unfold form
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem form_smul (m : n → ℝ) (ψ φ : n → ℂ) (a : ℂ) : form m ψ (a • φ) = a * form m ψ φ := by
  unfold form
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem form_zero (m : n → ℝ) (ψ : n → ℂ) : form m ψ 0 = 0 := by
  simp [form]

theorem form_P (m : n → ℝ) (ψ : n → ℂ) (c : n) : form m ψ (P c *ᵥ ψ) = (m c : ℂ) * conj (ψ c) * ψ c := by
  unfold form P
  rw [Finset.sum_eq_single c]
  · simp [Matrix.mulVec_diagonal]
  · intro b _ hb
    simp [Matrix.mulVec_diagonal, Pi.single_apply, hb]
  · simp

/-- **`⟨ψ, Bψ⟩` is real** for a real step balanced for the masses. -/
theorem form_B_real (B : Matrix n n ℂ) (m : n → ℝ) (hreal : ∀ i j, conj (B i j) = B i j)
    (hsym : ∀ i j, (m i : ℂ) * B i j = m j * B j i) (ψ : n → ℂ) : conj (form m ψ (B *ᵥ ψ)) = form m ψ (B *ᵥ ψ) := by
  have e : form m ψ (B *ᵥ ψ) = ∑ i, ∑ j, (m i : ℂ) * B i j * (conj (ψ i) * ψ j) := by
    unfold form
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, map_sum]
  simp only [map_sum, map_mul, Complex.conj_ofReal, hreal, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsym a b]
  ring

/-- **A null vector of the opened matrix gives a real quadratic**: `(1 + qu²)N − uβ + (u − qu²)M = 0`. -/
theorem null_quadratic (B : Matrix n n ℂ) (m : n → ℝ) (c : n) (q u : ℂ) {ψ : n → ℂ}
    (hψ : ((1 + q * u ^ 2) • (1 : Matrix n n ℂ) - u • B + (u - q * u ^ 2) • P c) *ᵥ ψ = 0) :
    (1 + q * u ^ 2) * form m ψ ψ - u * form m ψ (B *ᵥ ψ) + (u - q * u ^ 2) * ((m c : ℂ) * conj (ψ c) * ψ c) = 0 := by
  have h0 := congrArg (form m ψ) hψ
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, form_add, form_sub, form_smul, form_smul, form_smul, form_P,
    form_zero] at h0
  exact h0

theorem form_self (m : n → ℝ) (ψ : n → ℂ) : form m ψ ψ = ((∑ i, m i * ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  unfold form
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Complex.conj_mul']

/-- **Every non-real resonance lies on or outside the critical circle**, and on it exactly when it is dark at the opened cell:
it has a null vector `ψ` with `q|u|²(N − M) = N`, `N = Σ mᵢ|ψᵢ|²`, `M = m_c|ψ_c|²`. -/
theorem resonance_outside (B : Matrix n n ℂ) (m : n → ℝ) (hm : ∀ i, 0 < m i) (hreal : ∀ i j, conj (B i j) = B i j)
    (hsym : ∀ i j, (m i : ℂ) * B i j = m j * B j i) (c : n) {q : ℝ} (hq : 0 < q) {u : ℂ} (hu : u.im ≠ 0)
    (h0 : Dop B c q u = 0) :
    ∃ ψ : n → ℂ, ψ ≠ 0 ∧
      q * ‖u‖ ^ 2 * ((∑ i, m i * ‖ψ i‖ ^ 2) - m c * ‖ψ c‖ ^ 2) = ∑ i, m i * ‖ψ i‖ ^ 2 ∧
      1 ≤ q * ‖u‖ ^ 2 ∧ (q * ‖u‖ ^ 2 = 1 ↔ ψ c = 0) := by
  unfold Dop at h0
  obtain ⟨ψ, hne, hψ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine ⟨ψ, hne, ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ i, m i * ‖ψ i‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = m c * ‖ψ c‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, (β : ℂ) = form m ψ (B *ᵥ ψ) :=
    ⟨_, Complex.conj_eq_iff_re.1 (form_B_real B m hreal hsym ψ)⟩
  rw [← hN, ← hM]
  have hNc : form m ψ ψ = (N : ℂ) := by rw [form_self, hN]
  have hMc : (m c : ℂ) * conj (ψ c) * ψ c = (M : ℂ) := by
    rw [hM, mul_assoc, Complex.conj_mul']
    push_cast
    ring
  have E0 := null_quadratic B m c (q : ℂ) u hψ
  rw [hNc, ← hβ, hMc] at E0
  have E : ((q * (N - M) : ℝ) : ℂ) * u ^ 2 - ((β - M : ℝ) : ℂ) * u + (N : ℂ) = 0 := by
    push_cast
    linear_combination E0
  have Ec := congrArg conj E
  simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal, map_zero] at Ec
  have hsub : u - conj u ≠ 0 := by
    rw [Complex.sub_conj]
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero hu) Complex.I_ne_zero
  have hb : ((β - M : ℝ) : ℂ) = ((q * (N - M) : ℝ) : ℂ) * (u + conj u) := by
    have k : (u - conj u) * (((q * (N - M) : ℝ) : ℂ) * (u + conj u) - ((β - M : ℝ) : ℂ)) = 0 := by
      linear_combination E - Ec
    have := (mul_eq_zero.1 k).resolve_left hsub
    linear_combination -this
  have key : ((q * (N - M) : ℝ) : ℂ) * (u * conj u) = (N : ℂ) := by
    linear_combination (-1 : ℂ) * E + (-u) * hb
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at key
  have key' : q * (N - M) * ‖u‖ ^ 2 = N := by exact_mod_cast key
  have hNpos : 0 < N := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [hN]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hm j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hm i) (pow_pos (norm_pos_iff.2 hi) 2)⟩
  have hMle : M ≤ N := by
    rw [hM, hN]
    exact Finset.single_le_sum (f := fun i => m i * ‖ψ i‖ ^ 2)
      (fun j _ => mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ c)
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (hm c).le (sq_nonneg _)
  refine ⟨by linear_combination key', ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    nlinarith [mul_nonneg (sub_nonneg.2 hMle) (sub_pos.2 hlt).le]
  · constructor
    · intro h1
      have hM' : M = 0 := by linear_combination (-1 : ℝ) * key' + (N - M) * h1
      have h3 : m c * ‖ψ c‖ ^ 2 = 0 := by rw [← hM]; exact hM'
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (hm c).ne'
      · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)
    · intro hc
      have hM' : M = 0 := by rw [hM, hc, norm_zero]; ring
      have k : (q * ‖u‖ ^ 2 - 1) * N = 0 := by rw [hM'] at key'; linear_combination key'
      exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_right hNpos.ne')

/-- **In `u = q^{−s}` every non-real resonance has `Re s ≤ ½`**, with `Re s = ½` exactly for a mode dark at the opened cell. -/
theorem resonance_left_of_line (B : Matrix n n ℂ) (m : n → ℝ) (hm : ∀ i, 0 < m i) (hreal : ∀ i j, conj (B i j) = B i j)
    (hsym : ∀ i j, (m i : ℂ) * B i j = m j * B j i) (c : n) {q : ℝ} (hq : 1 < q) {s : ℂ}
    (hu : ((q : ℂ) ^ (-s)).im ≠ 0) (h0 : Dop B c q ((q : ℂ) ^ (-s)) = 0) :
    s.re ≤ 1 / 2 ∧ ∃ ψ : n → ℂ, ψ ≠ 0 ∧ (s.re = 1 / 2 ↔ ψ c = 0) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨ψ, hne, -, h1, h2⟩ := resonance_outside B m hm hreal hsym c hq0 hu h0
  have hn : ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  have hpow : q * ‖(q : ℂ) ^ (-s)‖ ^ 2 = q ^ (1 - 2 * s.re) := by
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
      show (1 - 2 * s.re : ℝ) = 1 + (-s.re * ((2 : ℕ) : ℝ)) by push_cast; ring, Real.rpow_add hq0, Real.rpow_one]
  rw [hpow] at h1 h2
  have hle : s.re ≤ 1 / 2 := by
    by_contra hlt
    push_neg at hlt
    have := Real.rpow_lt_one_of_one_lt_of_neg hq (show 1 - 2 * s.re < 0 by linarith)
    linarith
  refine ⟨hle, ψ, hne, ?_⟩
  rw [← h2]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    by_contra hne'
    have hlt : 1 - 2 * s.re > 0 := by
      rcases lt_or_eq_of_le hle with k | k
      · linarith
      · exact absurd k hne'
    have := Real.one_lt_rpow hq hlt
    linarith

/-! ## At 167 -/

/-- The two copies of `B₂(167)` in the tree are one matrix. -/
theorem brandt_same : RH.Thesis.Ramanujan167.brandt167 = RH.Connect.BrandtGolden.brandt167 := by decide +kernel

/-- `B₂(167)` is balanced for `mass167` (`RH.TurokLetter.massForm167_symm`). -/
theorem balance_167 (i j : Fin 15) :
    ((RH.Connect.BrandtGolden.mass167 i : ℝ) : ℂ) * RH.OpenEnd.At167.B i j =
      ((RH.Connect.BrandtGolden.mass167 j : ℝ) : ℂ) * RH.OpenEnd.At167.B j i := by
  have h := congrFun (congrFun RH.TurokLetter.massForm167_symm j) i
  simp only [Matrix.transpose_apply, RH.TurokLetter.massForm167, Matrix.diagonal_mul] at h
  have hz : (RH.Connect.BrandtGolden.mass167 i : ℂ) * (RH.Thesis.Ramanujan167.brandt167 i j : ℂ) =
      (RH.Connect.BrandtGolden.mass167 j : ℂ) * (RH.Thesis.Ramanujan167.brandt167 j i : ℂ) := by
    rw [brandt_same]
    exact_mod_cast h
  simpa [RH.OpenEnd.At167.B] using hz

/-- **At 167, opened at any cell, every non-real resonance `u = 2^{−s}` has `Re s ≤ ½`**, on the line only for a mode dark there. -/
theorem resonance_167 (c : Fin 15) {s : ℂ} (hu : ((2 : ℂ) ^ (-s)).im ≠ 0)
    (h0 : Dop RH.OpenEnd.At167.B c 2 ((2 : ℂ) ^ (-s)) = 0) :
    s.re ≤ 1 / 2 ∧ ∃ ψ : Fin 15 → ℂ, ψ ≠ 0 ∧ (s.re = 1 / 2 ↔ ψ c = 0) := by
  have hm : ∀ i, 0 < ((RH.Connect.BrandtGolden.mass167 i : ℝ)) := by
    have : ∀ i, 0 < RH.Connect.BrandtGolden.mass167 i := by decide
    exact fun i => by exact_mod_cast this i
  have hreal : ∀ i j, conj (RH.OpenEnd.At167.B i j) = RH.OpenEnd.At167.B i j := fun i j => by
    simp [RH.OpenEnd.At167.B]
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  exact resonance_left_of_line RH.OpenEnd.At167.B (fun i => (RH.Connect.BrandtGolden.mass167 i : ℝ)) hm hreal
    balance_167 c (q := 2) one_lt_two (s := s) (by rw [h2]; exact hu) (by rw [h2]; exact h0)

end RH.OpenEnd.ResonanceLocation
