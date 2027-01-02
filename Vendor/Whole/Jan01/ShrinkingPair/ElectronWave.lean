import Vendor.Whole.Jan01.ShrinkingPair.OneWave

/-!
# Dirac's electron in a field: from the sea to the air with the chance `e^(−π(m² + p²)/ε)`

Tom, 2027-01-01: "now prove how often pairs form". Dirac's equation for an electron of mass `m` in a uniform field that pulls with the force `ε` along the third axis, with `ħ = c = 1`. In Dirac's picture the levels below are full; a pair is an electron that has come up from below, and the place it left.

* **`dirac_plane`**: for a wave with the momentum `p` the equation is `i ψ' = ((p₃ + εt) A + M) ψ` with two matrices, `A² = 1`, `M² = m² + p₁² + p₂²`, `AM = −MA` (`dirac_split`). `dirac_matrices`: such matrices exist.
* **`levels`**: the energies are `±√((p₃ + εt)² + μ²)`, `μ² = m² + p₁² + p₂²`: two levels, never nearer than `2μ`, two rest masses. **`energy_up`**: the part with `A = 1` has the energy `p₃ + εt`: it is the lower level long before and the upper one long after.
* **`sea_to_air`**: whatever wave starts wholly in the lower level, the share of it above at the end is `e^(−πμ²/ε)`, exactly. **`electron_chance`**: for Dirac's electron, `e^(−π(m² + p₁² + p₂²)/ε)`.
* **`bang_chance`**: the same law with the mass growing as `γt` and no field: then the share is `e^(−πp²/γ)`. That is the neutrinos made at the big bang of Boyle, Finn and Turok (their (125), `literature/papers/boyle2018neutrinodm.md`), which the tree did not have.

**What it teaches.** The price of a pair, two rest masses, stands in the law as the nearest distance of the two levels, and the field sets how fast they pass. Charge in a field and mass in a growing universe are the same law.

**Triviality check.** Each component of the wave is a wave of `OneWave.lean`, with `κ² = μ²/ε`. Schwinger 1951, Nikishov 1969 for the result.

**Not here.** The field of the made pairs on the field that makes them, and the force between the two.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.ElectronWave

open Complex Filter Topology Matrix RH.ShrinkingPair.OneWave

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. Two matrices -/

section split
variable {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℂ} {μ p ε : ℝ} {ψ : ℝ → Fin n → ℂ}

/-- Two matrices that exchange with a minus, one with square 1, the other with square `μ²`. -/
structure Split (A M : Matrix (Fin n) (Fin n) ℂ) (μ : ℝ) : Prop where
  one : A * A = 1
  anti : A * M = -(M * A)
  sq : M * M = ((μ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  hermA : A.IsHermitian
  hermM : M.IsHermitian

/-- The energy at the time `t`. -/
def H (A M : Matrix (Fin n) (Fin n) ℂ) (r : ℝ) : Matrix (Fin n) (Fin n) ℂ := (r : ℂ) • A + M

/-- **The law**: `i ψ' = ((p + εt) A + M) ψ`. -/
def Law (A M : Matrix (Fin n) (Fin n) ℂ) (p ε : ℝ) (ψ : ℝ → Fin n → ℂ) : Prop :=
  ∀ t j, HasDerivAt (fun t => ψ t j) (-I * (H A M (p + ε * t) *ᵥ ψ t) j) t

/-- **Two levels, never nearer than `2μ`.** -/
theorem levels (S : Split A M μ) (r : ℝ) : H A M r * H A M r = ((r ^ 2 + μ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have h1 : H A M r * H A M r = ((r : ℂ) * r) • (A * A) + (r : ℂ) • (A * M + M * A) + M * M := by
    rw [H, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_add]; abel
  rw [h1, S.one, S.anti, S.sq, neg_add_cancel, smul_zero, add_zero, ← add_smul]
  congr 1; push_cast; ring

/-- The part with `A = 1`, and the part with `A = −1`. -/
def up (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Fin n → ℂ := (1 / 2 : ℂ) • (v + A *ᵥ v)

def dn (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Fin n → ℂ := (1 / 2 : ℂ) • (v - A *ᵥ v)

/-- How much of a wave there is. -/
def weight (v : Fin n → ℂ) : ℝ := ∑ j, ‖v j‖ ^ 2

theorem weight_eq (v : Fin n → ℂ) : ((weight v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [weight, dotProduct]; push_cast
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.star_apply, star_def, conj_mul']

theorem up_add_dn (v : Fin n → ℂ) : up A v + dn A v = v := by rw [up, dn, ← smul_add]; funext j; simp; ring

theorem up_fix (S : Split A M μ) (v : Fin n → ℂ) : A *ᵥ up A v = up A v := by
  rw [up, mulVec_smul, mulVec_add, mulVec_mulVec, S.one, one_mulVec, add_comm]

/-- **The energy of the upper part is `p + εt`**: below zero long before, above long after. -/
theorem energy_up (S : Split A M μ) {u : Fin n → ℂ} (hu : A *ᵥ u = u) (r : ℝ) : star u ⬝ᵥ (H A M r *ᵥ u) = (r : ℂ) * (weight u : ℝ) := by
  have h1 : star u ⬝ᵥ (M *ᵥ u) = 0 := by
    have h2 : star u ⬝ᵥ (M *ᵥ u) = star u ⬝ᵥ (A *ᵥ (M *ᵥ u)) := by
      rw [dotProduct_mulVec (star u) A, ← S.hermA.eq, ← star_mulVec, hu]
    have h3 : star u ⬝ᵥ (A *ᵥ (M *ᵥ u)) = -(star u ⬝ᵥ (M *ᵥ u)) := by
      rw [mulVec_mulVec, S.anti, neg_mulVec, ← mulVec_mulVec, hu, dotProduct_neg]
    have h4 : star u ⬝ᵥ (M *ᵥ u) = -(star u ⬝ᵥ (M *ᵥ u)) := h2.trans h3
    exact self_eq_neg.1 h4
  rw [H, add_mulVec, smul_mulVec, hu, dotProduct_add, h1, add_zero, dotProduct_smul, weight_eq, smul_eq_mul]

theorem weight_mul {B : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hB : B.IsHermitian) (hs : B * B = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) : weight (B *ᵥ v) = c * weight v := by
  have h1 : ((weight (B *ᵥ v) : ℝ) : ℂ) = ((c * weight v : ℝ) : ℂ) := by
    rw [weight_eq, star_mulVec, hB.eq, ← dotProduct_mulVec, mulVec_mulVec, hs, smul_mulVec, one_mulVec, dotProduct_smul, ← weight_eq, smul_eq_mul, ofReal_mul]
  exact ofReal_injective h1

theorem weight_split (S : Split A M μ) (v : Fin n → ℂ) : weight (up A v) + weight (dn A v) = weight v := by
  have h1 : weight (A *ᵥ v) = weight v := by
    have := weight_mul (c := 1) S.hermA (by rw [S.one, ofReal_one, one_smul]) v
    rwa [one_mul] at this
  have h2 : weight (up A v) + weight (dn A v) = (weight v + weight (A *ᵥ v)) / 2 := by
    simp only [weight]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ‖(1 / 2 : ℂ) * (v j + (A *ᵥ v) j)‖ ^ 2 + ‖(1 / 2 : ℂ) * (v j - (A *ᵥ v) j)‖ ^ 2 = _
    have p := parallelogram_law_with_norm ℝ (v j) ((A *ᵥ v) j)
    rw [norm_mul, norm_mul, mul_pow, mul_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    nlinarith [p]
  rw [h2, h1]; ring

theorem mulVec_deriv {φ : Fin n → ℂ} {t : ℝ} (B : Matrix (Fin n) (Fin n) ℂ) (h : ∀ j, HasDerivAt (fun t => ψ t j) (φ j) t) (i : Fin n) : HasDerivAt (fun t => (B *ᵥ ψ t) i) ((B *ᵥ φ) i) t := by
  have h1 : HasDerivAt (fun t => ∑ j, B i j * ψ t j) (∑ j, B i j * φ j) t := HasDerivAt.fun_sum fun j _ => (h j).const_mul (B i j)
  exact h1

/-- The two parts of a component, as a wave of `OneWave.lean`: the time is `x/√ε − p/ε`. -/
theorem component (S : Split A M μ) (hμ : 0 < μ) (hε : 0 < ε) (h : Law A M p ε ψ) (j : Fin n) :
    Wave (μ / √ε) (fun x => up A (ψ (x / √ε - p / ε)) j) fun x => (μ : ℂ)⁻¹ * (M *ᵥ dn A (ψ (x / √ε - p / ε))) j := by
  have s0 : 0 < √ε := Real.sqrt_pos.2 hε
  have ss : √ε * √ε = ε := Real.mul_self_sqrt hε.le
  have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hs' : ((√ε : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 s0.ne'
  have tm : ∀ x : ℝ, p + ε * (x / √ε - p / ε) = √ε * x := fun x => by
    have : ε * (x / √ε - p / ε) = ε / √ε * x - p := by fsr
    rw [this, Real.div_sqrt]; ring
  have dt : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x / √ε - p / ε) (1 / √ε) x := fun x => ((hasDerivAt_id x).div_const _).sub_const _
  have AH : ∀ (r : ℝ) (v : Fin n → ℂ), A *ᵥ (H A M r *ᵥ v) = (r : ℂ) • v - M *ᵥ (A *ᵥ v) := fun r v => by
    rw [H, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, mulVec_mulVec, S.one, one_mulVec, mulVec_mulVec, S.anti, neg_mulVec, mulVec_mulVec, sub_eq_add_neg]
  have uH : ∀ (r : ℝ) (v : Fin n → ℂ), up A (H A M r *ᵥ v) = (r : ℂ) • up A v + M *ᵥ dn A v := fun r v => by
    rw [up, AH, H, up, dn, mulVec_smul, mulVec_sub, add_mulVec, smul_mulVec]
    funext j; simp; ring
  have dH : ∀ (r : ℝ) (v : Fin n → ℂ), M *ᵥ dn A (H A M r *ᵥ v) = -((r : ℂ) • (M *ᵥ dn A v)) + ((μ ^ 2 : ℝ) : ℂ) • up A v := fun r v => by
    have e1 : dn A (H A M r *ᵥ v) = -((r : ℂ) • dn A v) + M *ᵥ up A v := by
      rw [dn, AH, H, up, dn, mulVec_smul, mulVec_add, add_mulVec, smul_mulVec]
      funext j; simp; ring
    rw [e1, mulVec_add, mulVec_neg, mulVec_smul, mulVec_mulVec, S.sq, smul_mulVec, one_mulVec]
  have law : ∀ t j, HasDerivAt (fun t => ψ t j) ((-I • (H A M (p + ε * t) *ᵥ ψ t)) j) t := fun t j => h t j
  constructor
  · intro x
    have h1 : HasDerivAt (fun t => up A (ψ t) j) (up A (-I • (H A M (p + ε * (x / √ε - p / ε)) *ᵥ ψ (x / √ε - p / ε))) j) (x / √ε - p / ε) :=
      ((law _ j).add (mulVec_deriv A (law _) j)).const_mul (1 / 2 : ℂ)
    refine (h1.scomp x (dt x)).congr_deriv ?_
    have e2 : ∀ w : Fin n → ℂ, up A (-I • w) = -I • up A w := fun w => by rw [up, up, mulVec_smul, ← smul_add, smul_comm]
    rw [e2, uH, tm, real_smul]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    fsr
  · intro x
    have h2 : ∀ i, HasDerivAt (fun t => dn A (ψ t) i) (dn A (-I • (H A M (p + ε * (x / √ε - p / ε)) *ᵥ ψ (x / √ε - p / ε))) i) (x / √ε - p / ε) := fun i =>
      ((law _ i).sub (mulVec_deriv A (law _) i)).const_mul (1 / 2 : ℂ)
    have h1 := (mulVec_deriv (ψ := fun t => dn A (ψ t)) M h2 j).const_mul ((μ : ℂ)⁻¹)
    refine (h1.scomp x (dt x)).congr_deriv ?_
    have e2 : ∀ w : Fin n → ℂ, M *ᵥ dn A (-I • w) = -I • (M *ᵥ dn A w) := fun w => by
      have e3 : dn A (-I • w) = -I • dn A w := by rw [dn, dn, mulVec_smul, ← smul_sub, smul_comm]
      rw [e3, mulVec_smul]
    rw [e2, dH, tm, real_smul]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    push_cast
    fsr

/-- **From the sea to the air**: of every wave that starts wholly in the lower level, the share `e^(−πμ²/ε)` is in the upper one at the end, exactly. -/
theorem sea_to_air (S : Split A M μ) (hμ : 0 < μ) (hε : 0 < ε) (h : Law A M p ε ψ) (sea : Tendsto (fun t => weight (dn A (ψ t))) atBot (𝓝 0)) :
    Tendsto (fun t => weight (up A (ψ t))) atTop (𝓝 (weight (ψ 0) * Real.exp (-(Real.pi * (μ ^ 2 / ε))))) := by
  have s0 : 0 < √ε := Real.sqrt_pos.2 hε
  have ss : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have κ0 : 0 < μ / √ε := div_pos hμ s0
  have W := fun j => component S hμ hε h j
  have hM : ∀ v : Fin n → ℂ, ∑ j, ‖(μ : ℂ)⁻¹ * (M *ᵥ v) j‖ ^ 2 = weight v := fun v => by
    have h1 := weight_mul S.hermM S.sq v
    have : ∀ j, ‖(μ : ℂ)⁻¹ * (M *ᵥ v) j‖ ^ 2 = (μ ^ 2)⁻¹ * ‖(M *ᵥ v) j‖ ^ 2 := fun j => by
      rw [norm_mul, mul_pow, norm_inv, norm_real, Real.norm_of_nonneg hμ.le, inv_pow]
    simp only [this]
    rw [← Finset.mul_sum]
    show (μ ^ 2)⁻¹ * weight (M *ᵥ v) = _
    rw [h1, inv_mul_cancel_left₀ (pow_ne_zero 2 hμ.ne')]
  have low : ∀ j, Tendsto (fun x : ℝ => (μ : ℂ)⁻¹ * (M *ᵥ dn A (ψ (x / √ε - p / ε))) j) atBot (𝓝 0) := fun j => by
    have l1 : Tendsto (fun x : ℝ => x / √ε - p / ε) atBot atBot := tendsto_atBot_add_const_right _ _ (tendsto_id.atBot_div_const s0)
    have l2 := (sea.comp l1).sqrt
    rw [Real.sqrt_zero] at l2
    refine squeeze_zero_norm (fun x => ?_) l2
    refine Real.le_sqrt_of_sq_le ?_
    show _ ≤ weight (dn A (ψ (x / √ε - p / ε)))
    rw [← hM]
    exact Finset.single_le_sum (f := fun j => ‖(μ : ℂ)⁻¹ * (M *ᵥ dn A (ψ (x / √ε - p / ε))) j‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have key := tendsto_finset_sum Finset.univ fun j _ => (chance κ0 (W j) (low j)).1
  have tot : ∑ j, (‖up A (ψ (0 / √ε - p / ε)) j‖ ^ 2 + ‖(μ : ℂ)⁻¹ * (M *ᵥ dn A (ψ (0 / √ε - p / ε))) j‖ ^ 2) * Real.exp (-(Real.pi * (μ / √ε) ^ 2)) = weight (ψ 0) * Real.exp (-(Real.pi * (μ ^ 2 / ε))) := by
    have h1 : ∀ x : ℝ, ∑ j, (‖up A (ψ (x / √ε - p / ε)) j‖ ^ 2 + ‖(μ : ℂ)⁻¹ * (M *ᵥ dn A (ψ (x / √ε - p / ε))) j‖ ^ 2) = weight (ψ (x / √ε - p / ε)) := fun x => by
      rw [Finset.sum_add_distrib, hM]; exact weight_split S _
    have h2 : (p / √ε) / √ε - p / ε = 0 := by rw [div_div, ← sq, ss, sub_self]
    have h3 := h1 (p / √ε)
    rw [h2] at h3
    rw [← Finset.sum_mul, div_pow, ss, ← h3]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      have := share_kept (W j) 0 (p / √ε)
      simp only [h2] at this
      exact this
  have key' : Tendsto (fun x : ℝ => ∑ j, ‖up A (ψ (x / √ε - p / ε)) j‖ ^ 2) atTop (𝓝 (weight (ψ 0) * Real.exp (-(Real.pi * (μ ^ 2 / ε))))) := by rw [← tot]; exact key
  have l3 : Tendsto (fun t : ℝ => √ε * (t + p / ε)) atTop atTop := (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop s0
  refine (key'.comp l3).congr fun t => ?_
  have e : √ε * (t + p / ε) / √ε - p / ε = t := by rw [mul_div_cancel_left₀ _ s0.ne']; ring
  show ∑ j, ‖up A (ψ (√ε * (t + p / ε) / √ε - p / ε)) j‖ ^ 2 = weight (up A (ψ t))
  rw [e]; rfl

end split

/-! ## 2. Dirac's electron -/

/-- Dirac's matrices: squares 1, each two exchange with a minus. -/
structure IsDirac (α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (β : Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  sqα : ∀ k, α k * α k = 1
  sqβ : β * β = 1
  antiα : ∀ k l, k ≠ l → α k * α l = -(α l * α k)
  antiβ : ∀ k, α k * β = -(β * α k)
  hermα : ∀ k, (α k).IsHermitian
  hermβ : β.IsHermitian

/-- Dirac's own. -/
def a0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

def a1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, -I; 0, 0, I, 0; 0, -I, 0, 0; I, 0, 0, 0]

def a2 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]

def bet : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

def alp : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ := ![a0, a1, a2]

theorem sq_a0 : a0 * a0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [a0, Matrix.mul_apply, Fin.sum_univ_four]

theorem sq_a1 : a1 * a1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [a1, Matrix.mul_apply, Fin.sum_univ_four]

theorem sq_a2 : a2 * a2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [a2, Matrix.mul_apply, Fin.sum_univ_four]

theorem sq_bet : bet * bet = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [bet, Matrix.mul_apply, Fin.sum_univ_four]

theorem anti_a0_a1 : a0 * a1 = -(a1 * a0) := by ext i j; fin_cases i <;> fin_cases j <;> simp [a0, a1, Matrix.mul_apply, Fin.sum_univ_four]

theorem anti_a0_a2 : a0 * a2 = -(a2 * a0) := by ext i j; fin_cases i <;> fin_cases j <;> simp [a0, a2, Matrix.mul_apply, Fin.sum_univ_four]

theorem anti_a1_a2 : a1 * a2 = -(a2 * a1) := by ext i j; fin_cases i <;> fin_cases j <;> simp [a1, a2, Matrix.mul_apply, Fin.sum_univ_four]

theorem anti_a0_bet : a0 * bet = -(bet * a0) := by ext i j; fin_cases i <;> fin_cases j <;> simp [a0, bet, Matrix.mul_apply, Fin.sum_univ_four]

theorem anti_a1_bet : a1 * bet = -(bet * a1) := by ext i j; fin_cases i <;> fin_cases j <;> simp [a1, bet, Matrix.mul_apply, Fin.sum_univ_four]

theorem anti_a2_bet : a2 * bet = -(bet * a2) := by ext i j; fin_cases i <;> fin_cases j <;> simp [a2, bet, Matrix.mul_apply, Fin.sum_univ_four]

theorem herm_a0 : a0.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [a0, Matrix.conjTranspose_apply]

theorem herm_a1 : a1.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [a1, Matrix.conjTranspose_apply]

theorem herm_a2 : a2.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [a2, Matrix.conjTranspose_apply]

theorem herm_bet : bet.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [bet, Matrix.conjTranspose_apply]

/-- **Such matrices exist.** -/
theorem dirac_matrices : IsDirac alp bet := by
  have flip : ∀ {x y : Matrix (Fin 4) (Fin 4) ℂ}, x * y = -(y * x) → y * x = -(x * y) := fun h => by rw [h, neg_neg]
  refine ⟨fun k => ?_, sq_bet, fun k l hkl => ?_, fun k => ?_, fun k => ?_, herm_bet⟩
  · fin_cases k
    exacts [sq_a0, sq_a1, sq_a2]
  · fin_cases k <;> fin_cases l
    exacts [absurd rfl hkl, anti_a0_a1, anti_a0_a2, flip anti_a0_a1, absurd rfl hkl, anti_a1_a2, flip anti_a0_a2, flip anti_a1_a2, absurd rfl hkl]
  · fin_cases k
    exacts [anti_a0_bet, anti_a1_bet, anti_a2_bet]
  · fin_cases k
    exacts [herm_a0, herm_a1, herm_a2]

/-- The levels below are two for every momentum: the two turns of the electron. -/
theorem two_turns (v : Fin 4 → ℂ) : alp 2 *ᵥ v = v ↔ v 2 = v 0 ∧ v 3 = -v 1 := by
  have h0 : (alp 2 *ᵥ v) = ![v 2, -v 3, v 0, -v 1] := by funext i; fin_cases i <;> simp [alp, a2, mulVec, dotProduct, Fin.sum_univ_four]
  rw [h0]
  constructor
  · intro h; exact ⟨congrFun h 0, (congrFun h 3).symm⟩
  · rintro ⟨h1, h2⟩; funext i; fin_cases i <;> simp [h1, h2]

section dirac
variable {α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ} {β : Matrix (Fin 4) (Fin 4) ℂ} {m ε : ℝ}

/-- What is across the field: two momenta and the mass. -/
def across (α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (β : Matrix (Fin 4) (Fin 4) ℂ) (m : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ := (p 0 : ℂ) • α 0 + (p 1 : ℂ) • α 1 + (m : ℂ) • β

/-- **Dirac's equation in a field that pulls with the force `ε` along the third axis**: `i ∂ψ/∂t = Σ αₖ (−i∂ₖ) ψ + εt α₃ ψ + m β ψ`. -/
def Dirac (α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (β : Matrix (Fin 4) (Fin 4) ℂ) (m ε : ℝ) (Ψ : ℝ → (Fin 3 → ℝ) → Fin 4 → ℂ) : Prop :=
  ∀ t y j, HasDerivAt (fun t => Ψ t y j) (-I * ((∑ k, α k *ᵥ fun i => -I * deriv (fun s : ℝ => Ψ t (y + Pi.single k s) i) 0) + ((ε * t : ℝ) : ℂ) • (α 2 *ᵥ Ψ t y) + (m : ℂ) • (β *ᵥ Ψ t y)) j) t

/-- A wave with the momentum `p`. -/
def plane (p : Fin 3 → ℝ) (ψ : ℝ → Fin 4 → ℂ) (t : ℝ) (y : Fin 3 → ℝ) : Fin 4 → ℂ := cexp (I * ((∑ k, p k * y k : ℝ) : ℂ)) • ψ t

theorem plane_at (p : Fin 3 → ℝ) (ψ : ℝ → Fin 4 → ℂ) (t : ℝ) (y : Fin 3 → ℝ) (i : Fin 4) : plane p ψ t y i = cexp (I * ((∑ k, p k * y k : ℝ) : ℂ)) * ψ t i := by
  simp only [plane, Pi.smul_apply, smul_eq_mul]

theorem shift_sum (p y : Fin 3 → ℝ) (k : Fin 3) (s : ℝ) : ∑ l, p l * (y + Pi.single k s : Fin 3 → ℝ) l = ∑ l, p l * y l + p k * s := by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · intro l _ hl; rw [Pi.single_eq_of_ne hl, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem plane_slope (p : Fin 3 → ℝ) (ψ : ℝ → Fin 4 → ℂ) (t : ℝ) (y : Fin 3 → ℝ) (k : Fin 3) (i : Fin 4) : -I * deriv (fun s : ℝ => plane p ψ t (y + Pi.single k s) i) 0 = (p k : ℂ) * plane p ψ t y i := by
  have h1 : ∀ s : ℝ, plane p ψ t (y + Pi.single k s) i = cexp (I * ((∑ k, p k * y k : ℝ) : ℂ) + I * p k * s) * ψ t i := fun s => by
    rw [plane_at, shift_sum]; congr 2; push_cast; ring
  have h2 : HasDerivAt (fun s : ℝ => cexp (I * ((∑ k, p k * y k : ℝ) : ℂ) + I * p k * s) * ψ t i) (cexp (I * ((∑ k, p k * y k : ℝ) : ℂ) + I * p k * (0 : ℝ)) * (I * p k) * ψ t i) 0 := by
    have h3 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
    exact ((((h3.const_mul (I * p k)).const_add (I * ((∑ k, p k * y k : ℝ) : ℂ))).congr_deriv (by ring)).cexp).mul_const _
  rw [funext h1, h2.deriv, ofReal_zero, mul_zero, add_zero, plane_at]
  linear_combination (-(p k * cexp (I * ((∑ k, p k * y k : ℝ) : ℂ)) * ψ t i)) * I_sq

/-- **For one momentum Dirac's equation is the law of two levels.** -/
theorem dirac_plane (p : Fin 3 → ℝ) (ψ : ℝ → Fin 4 → ℂ) : Dirac α β m ε (plane p ψ) ↔ Law (α 2) (across α β m p) (p 2) ε ψ := by
  have e0 : ∀ y : Fin 3 → ℝ, cexp (I * ((∑ k, p k * y k : ℝ) : ℂ)) ≠ 0 := fun y => Complex.exp_ne_zero _
  have e1 : ∀ t y, (∑ k, α k *ᵥ fun i => -I * deriv (fun s : ℝ => plane p ψ t (y + Pi.single k s) i) 0) + ((ε * t : ℝ) : ℂ) • (α 2 *ᵥ plane p ψ t y) + (m : ℂ) • (β *ᵥ plane p ψ t y) = cexp (I * ((∑ k, p k * y k : ℝ) : ℂ)) • (H (α 2) (across α β m p) (p 2 + ε * t) *ᵥ ψ t) := fun t y => by
    have h1 : ∀ k, (fun i => -I * deriv (fun s : ℝ => plane p ψ t (y + Pi.single k s) i) 0) = (p k : ℂ) • plane p ψ t y := fun k => funext fun i => plane_slope p ψ t y k i
    have s1 : (∑ k, α k *ᵥ fun i => -I * deriv (fun s : ℝ => plane p ψ t (y + Pi.single k s) i) 0) = ∑ k, α k *ᵥ ((p k : ℂ) • plane p ψ t y) := Finset.sum_congr rfl fun k _ => by rw [h1 k]
    rw [s1]
    simp only [mulVec_smul, plane, Fin.sum_univ_three, H, across, add_mulVec, smul_mulVec]
    funext j; simp; ring
  constructor
  · intro h t j
    have h1 := h t 0 j
    rw [e1] at h1
    have h2 := h1.const_mul (cexp (I * ((∑ k, p k * (0 : Fin 3 → ℝ) k : ℝ) : ℂ)))⁻¹
    have n0 := e0 0
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [Pi.smul_apply, smul_eq_mul]; fsr
    · show ψ s j = (cexp (I * ((∑ k, p k * (0 : Fin 3 → ℝ) k : ℝ) : ℂ)))⁻¹ * plane p ψ s 0 j
      rw [plane_at, inv_mul_cancel_left₀ n0]
  · intro h t y j
    have e2 : (fun t => plane p ψ t y j) = fun t => cexp (I * ((∑ k, p k * y k : ℝ) : ℂ)) * ψ t j := funext fun t => plane_at p ψ t y j
    rw [e1, e2]
    refine ((h t j).const_mul (cexp (I * ((∑ k, p k * y k : ℝ) : ℂ)))).congr_deriv ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem dirac_split (D : IsDirac α β) (p : Fin 3 → ℝ) (m : ℝ) : Split (α 2) (across α β m p) √(m ^ 2 + p 0 ^ 2 + p 1 ^ 2) := by
  have a02 := D.antiα 2 0 (by decide)
  have a12 := D.antiα 2 1 (by decide)
  have a01 := D.antiα 0 1 (by decide)
  have b0 := D.antiβ 0
  have b1 := D.antiβ 1
  have b2 := D.antiβ 2
  refine ⟨D.sqα 2, ?_, ?_, D.hermα 2, ?_⟩
  · rw [across, mul_add, mul_add, add_mul, add_mul, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, a02, a12, b2]
    simp only [smul_neg, neg_add]
  · rw [Real.sq_sqrt (by positivity), across]
    simp only [mul_add, add_mul, smul_mul_smul_comm, D.sqα, D.sqβ, a01, b0, b1]
    simp only [smul_neg]
    have c : ∀ (x y : ℝ) (N : Matrix (Fin 4) (Fin 4) ℂ), ((x : ℂ) * y) • N = ((y : ℂ) * x) • N := fun x y N => by rw [mul_comm]
    rw [c (p 1) (p 0), c m (p 0), c m (p 1)]
    have e : ((m ^ 2 + p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = ((p 0 : ℂ) * p 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + ((p 1 : ℂ) * p 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + ((m : ℂ) * m) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [← add_smul, ← add_smul]; congr 1; push_cast; ring
    rw [e]; abel
  · have sm : ∀ (x : ℝ) {N : Matrix (Fin 4) (Fin 4) ℂ}, N.IsHermitian → ((x : ℂ) • N).IsHermitian := fun x N hN => by
      rw [IsHermitian, conjTranspose_smul, hN.eq, star_def, conj_ofReal]
    exact ((sm _ (D.hermα 0)).add (sm _ (D.hermα 1))).add (sm _ D.hermβ)

/-- **Dirac's electron**: a wave of momentum `p` that starts wholly below comes up with the chance `e^(−π(m² + p₁² + p₂²)/ε)`. -/
theorem electron_chance (D : IsDirac α β) (hm : 0 < m) (hε : 0 < ε) {p : Fin 3 → ℝ} {ψ : ℝ → Fin 4 → ℂ} (h : Dirac α β m ε (plane p ψ)) (sea : Tendsto (fun t => weight (dn (α 2) (ψ t))) atBot (𝓝 0)) (one : weight (ψ 0) = 1) :
    Tendsto (fun t => weight (up (α 2) (ψ t))) atTop (𝓝 (Real.exp (-(Real.pi * ((m ^ 2 + p 0 ^ 2 + p 1 ^ 2) / ε))))) := by
  have μ0 : 0 < √(m ^ 2 + p 0 ^ 2 + p 1 ^ 2) := Real.sqrt_pos.2 (by positivity)
  have key := sea_to_air (dirac_split D p m) μ0 hε ((dirac_plane p ψ).1 h) sea
  rwa [one, one_mul, Real.sq_sqrt (by positivity)] at key

/-- **Mass that grows with the time in place of a field**: for `i ψ' = (γt β + Σ pₖ αₖ) ψ`, a neutrino near the big bang, the chance is `e^(−πp²/γ)`. -/
theorem bang_chance (D : IsDirac α β) {γ : ℝ} (hγ : 0 < γ) {p : Fin 3 → ℝ} (hp : p ≠ 0) {ψ : ℝ → Fin 4 → ℂ} (h : Law β ((p 0 : ℂ) • α 0 + (p 1 : ℂ) • α 1 + (p 2 : ℂ) • α 2) 0 γ ψ) (sea : Tendsto (fun t => weight (dn β (ψ t))) atBot (𝓝 0)) (one : weight (ψ 0) = 1) :
    Tendsto (fun t => weight (up β (ψ t))) atTop (𝓝 (Real.exp (-(Real.pi * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / γ))))) := by
  have pos : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
    have hk' : p k ≠ 0 := hk
    fin_cases k
    · have : p 0 ≠ 0 := hk'; positivity
    · have : p 1 ≠ 0 := hk'; positivity
    · have : p 2 ≠ 0 := hk'; positivity
  have S : Split β ((p 0 : ℂ) • α 0 + (p 1 : ℂ) • α 1 + (p 2 : ℂ) • α 2) √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    have ba : ∀ k, β * α k = -(α k * β) := fun k => by rw [D.antiβ k, neg_neg]
    have a01 := D.antiα 0 1 (by decide)
    have a02 := D.antiα 0 2 (by decide)
    have a12 := D.antiα 1 2 (by decide)
    refine ⟨D.sqβ, ?_, ?_, D.hermβ, ?_⟩
    · rw [mul_add, mul_add, add_mul, add_mul, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ba, ba, ba]
      simp only [smul_neg, neg_add]
    · rw [Real.sq_sqrt pos.le]
      simp only [mul_add, add_mul, smul_mul_smul_comm, D.sqα, a01, a02, a12]
      simp only [smul_neg]
      have c : ∀ (x y : ℝ) (N : Matrix (Fin 4) (Fin 4) ℂ), ((x : ℂ) * y) • N = ((y : ℂ) * x) • N := fun x y N => by rw [mul_comm]
      rw [c (p 1) (p 0), c (p 2) (p 0), c (p 2) (p 1)]
      have e : ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = ((p 0 : ℂ) * p 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + ((p 1 : ℂ) * p 1) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + ((p 2 : ℂ) * p 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [← add_smul, ← add_smul]; congr 1; push_cast; ring
      rw [e]; abel
    · have sm : ∀ (x : ℝ) {N : Matrix (Fin 4) (Fin 4) ℂ}, N.IsHermitian → ((x : ℂ) • N).IsHermitian := fun x N hN => by
        rw [IsHermitian, conjTranspose_smul, hN.eq, star_def, conj_ofReal]
      exact ((sm _ (D.hermα 0)).add (sm _ (D.hermα 1))).add (sm _ (D.hermα 2))
  have key := sea_to_air S (Real.sqrt_pos.2 pos) hγ h sea
  rwa [one, one_mul, Real.sq_sqrt pos.le] at key

end dirac

end RH.ShrinkingPair.ElectronWave

end

#print axioms RH.ShrinkingPair.ElectronWave.levels
#print axioms RH.ShrinkingPair.ElectronWave.energy_up
#print axioms RH.ShrinkingPair.ElectronWave.sea_to_air
#print axioms RH.ShrinkingPair.ElectronWave.dirac_matrices
#print axioms RH.ShrinkingPair.ElectronWave.two_turns
#print axioms RH.ShrinkingPair.ElectronWave.dirac_plane
#print axioms RH.ShrinkingPair.ElectronWave.electron_chance
#print axioms RH.ShrinkingPair.ElectronWave.bang_chance
