import Vendor.Whole.Dec30.MeasurementFrobenius.GoldenBell

/-!
# Nothing done to the far cell can be seen at the near one; on the golden pair, reading the far qubit changes the pair and not the near state

**The idea, from the derivation chain, §4.2.8 and Appendix R.** Two cells share a state. What is seen at the one when something is done to the other? §4.2.8 says: "No signal travels A→B." Appendix R says that information goes at 6.43 c. For any two finite systems and anything that can be done, the first is right.

* `near ρ`: what is seen at the near system: the sum of `ρ` over the far one (the partial trace). `near_sees`: every mean of a near observable is that of `near ρ`.
* **`near_channel`**: if the far system goes through any channel, `ρ ↦ Σ (1 ⊗ Kᵣ) ρ (1 ⊗ Kᵣ)†` with `Σ Kᵣ†Kᵣ = 1`, then `near ρ` is the same as before.
* **`far_reading`**: so reading the far system by any observable `W` with `W² = 1` changes nothing near.

**On the golden pair** (`RH.MeasurementFrobenius.omega`, from the golden block of `B₂(167)`).
* `bell_near`: each qubit alone is `½ · 1`, the state that says nothing. **`bell_not_product`**: and the pair is no product of two states.
* **`golden_far_reading`**: reading the far qubit by the golden `Z`, or by `X`, leaves the near one at `½ · 1`. **`reading_changes_pair`**: and it does change the pair: the chance to find the two different in the cell basis goes from `0` to `⅕`, for the near `0` and the far `1`.

**What it teaches.** The pair has more in it than its two halves, and the more is nowhere to be seen at one half. That is why `2√2` is possible and a message is not.

**Tom's sentence** (Appendix R): "Superluminal information transfer", "Effective speed: 6.43c", because "both nodes [are] reading from the same register", and "Entanglement = Shared resonance with global phase". **Corrected:** between two cells that share a quantum state nothing is transferred: whatever is done at the far cell, every chance at the near cell
stays what it was, and the pair shows itself only when the two records are brought together. Nor is the pair a register that both read: such a register gives at most `2` in the Bell experiment (`RH.ThesisCh11.Bell.local_mixture`) and the golden pair gives `2√2` (`chsh_golden`). The run of the appendix is a simulation of phases that follow one reference; it is not modelled here.

**What was there**, used by name: `omega`, `gZ`, `gX`, `Z_sq`, `X_sq` (`GoldenBell.lean`). `RH.ThesisCh11.Bell.no_signalling` is the sum of two numbers of the Bell table; the partial trace of matrices was not in the tree, nor in Mathlib (searched: partial trace, `traceRight`, `traceLeft`, reduced, marginal).

**Triviality check.** `near_channel` is the known no-communication theorem: one interchange of sums. Its content is that it asks nothing of the state.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.NoSignalling

open Matrix Finset
open scoped Kronecker

/-! ## Any two finite systems -/

section General

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- **What is seen at the near system**: the sum over the far one. -/
def near (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ := fun a a' => ∑ b, ρ (a, b) (a', b)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem near_sum {R : Type*} [Fintype R] (ρ : R → Matrix (A × B) (A × B) ℂ) : near (∑ r, ρ r) = ∑ r, near (ρ r) := by
  ext a a'
  simp only [near, Matrix.sum_apply]
  exact sum_comm

omit [DecidableEq A] in
/-- **Every mean of a near observable is a mean in `near ρ`.** -/
theorem near_sees (X : Matrix A A ℂ) (ρ : Matrix (A × B) (A × B) ℂ) : ((X ⊗ₖ (1 : Matrix B B ℂ)) * ρ).trace = (X * near ρ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, near, mul_sum, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  exact sum_congr rfl fun a _ => sum_comm

omit [DecidableEq B] in
/-- What one far matrix does, seen near. -/
theorem near_far (K : Matrix B B ℂ) (ρ : Matrix (A × B) (A × B) ℂ) (a a' : A) :
    near (((1 : Matrix A A ℂ) ⊗ₖ K) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ K)ᴴ) a a' = ∑ c, ∑ c', (Kᴴ * K) c' c * ρ (a, c) (a', c') := by
  have e : ∀ b, (((1 : Matrix A A ℂ) ⊗ₖ K) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ K)ᴴ) (a, b) (a', b) = ∑ c', ∑ c, K b c * ρ (a, c) (a', c') * star (K b c') := fun b => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single a']
    · refine sum_congr rfl fun c' _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single a, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply_eq, one_mul, sum_mul]
      · exact sum_congr rfl fun c _ => by rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      · intro x _ hx
        exact sum_eq_zero fun c _ => by rw [kroneckerMap_apply, Matrix.one_apply_ne hx.symm, zero_mul, zero_mul]
      · simp
    · intro x _ hx
      exact sum_eq_zero fun c' _ => by rw [conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply_ne hx.symm, zero_mul, star_zero, mul_zero]
    · simp
  simp only [near, e]
  rw [sum_comm, sum_congr rfl fun c' _ => sum_comm, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  refine sum_congr rfl fun c' _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  exact sum_congr rfl fun b _ => by rw [conjTranspose_apply]; ring

/-- **Nothing that is done to the far system is seen at the near one**: for every channel on the far side and every state. -/
theorem near_channel {R : Type*} [Fintype R] (K : R → Matrix B B ℂ) (hK : ∑ r, (K r)ᴴ * K r = 1) (ρ : Matrix (A × B) (A × B) ℂ) :
    near (∑ r, ((1 : Matrix A A ℂ) ⊗ₖ K r) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ K r)ᴴ) = near ρ := by
  rw [near_sum]
  ext a a'
  rw [Matrix.sum_apply]
  simp only [near_far]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  have h : ∀ c', ∑ r, ((K r)ᴴ * K r) c' c * ρ (a, c) (a', c') = (if c' = c then 1 else 0) * ρ (a, c) (a', c') := fun c' => by
    rw [← sum_mul, ← Matrix.sum_apply, hK, Matrix.one_apply]
  simp only [h, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

/-- The state after the far system has been read by `W`, and the answer not told: `½ (ρ + (1 ⊗ W) ρ (1 ⊗ W))`. -/
def readFar (W : Matrix B B ℂ) (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  (1 / 2 : ℂ) • (ρ + ((1 : Matrix A A ℂ) ⊗ₖ W) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ W)ᴴ)

/-- **Reading the far system changes nothing near**, for every observable `W` with `W†W = 1`. -/
theorem far_reading {W : Matrix B B ℂ} (hW : Wᴴ * W = 1) (ρ : Matrix (A × B) (A × B) ℂ) : near (readFar W ρ) = near ρ := by
  have h := near_channel (fun _ : Unit => W) (by simpa using hW) ρ
  rw [Fintype.sum_unique] at h
  ext a a'
  have h1 := congrFun (congrFun h a) a'
  simp only [near] at h1
  simp only [near, readFar, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← mul_sum, sum_add_distrib, h1]
  ring

end General

/-! ## The golden pair -/

section Golden

open RH.MeasurementFrobenius

/-- The state of the golden pair: `½ |ω⟩⟨ω|`. -/
def pair : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q => (1 / 2 : ℂ) * ((omega p : ℚ) : ℂ) * ((omega q : ℚ) : ℂ)

/-- **One qubit of the pair, alone, says nothing**: it is `½ · 1`. -/
theorem bell_near : near pair = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;> simp [near, pair, omega, Fin.sum_univ_two]

/-- **The pair is no product of two states.** -/
theorem bell_not_product : ¬∃ u v : Fin 2 → ℂ, ∀ p, ((omega p : ℚ) : ℂ) = u p.1 * v p.2 := by
  rintro ⟨u, v, h⟩
  have h00 := h (0, 0)
  have h01 := h (0, 1)
  have h11 := h (1, 1)
  simp [omega] at h00 h01 h11
  rcases h01 with h1 | h1
  · rw [h1, zero_mul] at h00; exact one_ne_zero h00
  · rw [h1, mul_zero] at h11; exact one_ne_zero h11

/-- The golden `Z`, over `ℂ`. -/
def Zc : Matrix (Fin 2) (Fin 2) ℂ := gZ.map (↑)

/-- The golden `X`, over `ℂ`. -/
def Xc : Matrix (Fin 2) (Fin 2) ℂ := gX.map (↑)

theorem unit_of {M : Matrix (Fin 2) (Fin 2) ℝ} (ht : Mᵀ = M) (h : M * M = 1) : (M.map ((↑) : ℝ → ℂ))ᴴ * M.map ((↑) : ℝ → ℂ) = 1 := by
  have e : (M.map ((↑) : ℝ → ℂ))ᴴ = M.map ((↑) : ℝ → ℂ) := by
    ext i j
    have := congrFun (congrFun ht i) j
    rw [transpose_apply] at this
    rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, this]
    exact Complex.conj_ofReal _
  rw [e]
  have h2 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N.map (Complex.ofRealHom : ℝ →+* ℂ)) h
  simp only [Matrix.map_mul] at h2
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h2
  exact h2

theorem Zc_unit : Zcᴴ * Zc = 1 := unit_of (by ext i j; fin_cases i <;> fin_cases j <;> simp [gZ, gZc, gM]) Z_sq

theorem Xc_unit : Xcᴴ * Xc = 1 := unit_of (by ext i j; fin_cases i <;> fin_cases j <;> simp [gX, gXc, gN]) X_sq

/-- **Reading the far golden qubit, by `Z` or by `X`, leaves the near one as it was**: `½ · 1`. -/
theorem golden_far_reading : near (readFar Zc pair) = (1 / 2 : ℂ) • 1 ∧ near (readFar Xc pair) = (1 / 2 : ℂ) • 1 :=
  ⟨(far_reading Zc_unit pair).trans bell_near, (far_reading Xc_unit pair).trans bell_near⟩

/-- **And it does change the pair**: the chance of the near `0` with the far `1` goes from `0` to `⅕`. -/
theorem reading_changes_pair : pair (0, 1) (0, 1) = 0 ∧ readFar Zc pair (0, 1) (0, 1) = 1 / 5 := by
  have s5 : ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ = 1 / 5 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨by simp [pair, omega], ?_⟩
  simp [readFar, pair, omega, Zc, gZ, gZc, gM, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply, conjTranspose_apply]
  linear_combination s5

end Golden

end RH.NightQuantum.NoSignalling

#print axioms RH.NightQuantum.NoSignalling.near_sees
#print axioms RH.NightQuantum.NoSignalling.near_channel
#print axioms RH.NightQuantum.NoSignalling.far_reading
#print axioms RH.NightQuantum.NoSignalling.bell_not_product
#print axioms RH.NightQuantum.NoSignalling.golden_far_reading
#print axioms RH.NightQuantum.NoSignalling.reading_changes_pair
