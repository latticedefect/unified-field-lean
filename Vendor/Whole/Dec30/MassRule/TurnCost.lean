import Vendor.Whole.Dec30.MassRule.MassRule

/-!
# Light that pays for its turns: the mass is the phase it picks up going once round the three colours

Tom, 2026-12-30: "Give each turn a cost. Sum over all paths with a weight per turn, and see what mass comes out".

It is Feynman's sum over the zigzag paths of light, on the lattice with three colours instead of two directions. `MassRule.lean` gives a path of
coloured light steps the mass squared `4 · #{pairs of different colours}` and leaves its length free. Here every path is summed, and nothing about
the length is chosen.

**What the tree had**, used by name: the three steps up `red`, `green`, `blue` of `RH.ColourStack`'s crystal (`RH.MassRule.up`). A search for the
sum over paths with a cost per turn found none.

**The sum.** A step of size `ε` keeps its colour with weight 1, turns to the next colour (red to green to blue to red) with weight `iεμ`, and to
the one before with `iεμ̄`; `μ` is any complex number. A step of colour `c` turns the phase by `εκ_c`.
* **`path_sum`**: the `n`-th power of any matrix, on a vector, is the sum over all paths of `n` steps of the product of its entries along the path.
* **`path_weight`**: for this matrix the weight of a path is `(iεμ)^R (iεμ̄)^L` times the phase of its displacement, with `R` turns one way and
  `L` the other. `phase_of_place`: that phase depends only on where the path ends.
* **`many_steps`**: `N` steps of size `t/N`, summed over all paths, tend to `exp(itH)` with `H = diag κ + turn μ`.

**What comes out.** `H` on the three colour waves `wave j = (1, ωʲ, ω²ʲ)`:
* **`wave_step`**: `H (wave j) = E_j wave j + K wave (j+1) + K̄ wave (j+2)`, `E_j = 2 Re(μωʲ)`, `K` the momentum. So at rest the energies are the
  three `E_j` (`rest_energies`).
* **`loop_product`**: `(E₀ − E₁)(E₁ − E₂)(E₂ − E₀) = 6√3 · Im μ³`. `μ³` is the weight of one round through the three colours. **`closes_iff`**: two
  of the three energies agree exactly when `Im μ³ = 0`, when the phase of the round closes up to a sign.
* **`pair_is_dirac`**: waves 1 and 2 form Dirac's equation in two space dimensions with the mass `√3 · Im μ` and the momentum `K`: the square of
  their block, from its centre, is `3 (Im μ)² + |K|²`. `half_speed`: the light it is made of has energy up to `2|K|` at that momentum, and reaches
  it, so the pair's own limiting speed is half of light's.
* **`mass_of_phase`**: with turns of size `m` and the phase `Φ` for one round, the mass is `√3 · m · sin(Φ/3)`.
* **`fair_turns_no_mass`**: if turning either way costs the same the pair has no mass. `mirror`: exchanging the two ways to turn exchanges waves 1 and
  2, which changes the sign of the mass.
* **`mass_shell`**, **`mass_shell_pair`**: the exact energies, a cubic, with the third wave kept. **`dirac_error`**: for an energy `x` of `H`,
  `|x − E₀| · |y² − (3 (Im μ)² + |K|²)| ≤ 2|K|² (|y| + |K|)`, `y` measured from the pair's centre: Dirac's relation up to third order.

**What it teaches.** The cost of a turn does not by itself make a mass: with a fair cost one wave is heavy and two stay massless. What gives the
pair a mass is that the turns have a hand, so that light going once round red, green and blue comes back with a phase that does not close. The
origin document has "phase closes: massless; phase does not close: massive" (§3.0, §T.5) for `429` and `428` cells; here it is a theorem with one
round of the colours for the loop, and with no count of cells.

**Triviality check.** `turn μ` is a circulant matrix, so its waves and energies are the Fourier transform of `ℤ/3`, and a pair of levels coupled by a
momentum is Dirac's equation wherever two levels meet. It is Haldane's mechanism on three states. `path_sum` is matrix multiplication and `many_steps`
the usual limit. The content is which quantity is the mass: `Im μ³`, the hand of one round.

**What is not here.** A value for `μ`, so no mass of a particle. The turn weights are put in; nothing here derives them, and `i` in them is Feynman's.
The two space dimensions are the layer; time is `[111]`. The half speed says that the pair does not have the same light cone as the steps.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurnCost

open Matrix Finset Filter Topology Complex
open RH.ColourStack RH.MassRule

/-! ### A power is a sum over paths -/

/-- **Sum over all paths**: the entries of a power are sums over the paths of `n` steps, from `a`, of the products of the entries along the path. -/
theorem path_sum {C R : Type*} [Fintype C] [DecidableEq C] [CommSemiring R] (M : Matrix C C R) (v : C → R) :
    ∀ (n : ℕ) (a : C), (M ^ n *ᵥ v) a =
      ∑ s : Fin n → C, (∏ i : Fin n, M ((Fin.cons a s : Fin (n + 1) → C) i.castSucc) (s i)) * v ((Fin.cons a s : Fin (n + 1) → C) (Fin.last n))
  | 0, a => by simp
  | n + 1, a => by
    rw [pow_succ', ← mulVec_mulVec, mulVec, dotProduct,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => C).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [path_sum M v n b, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ, mul_assoc]
    rfl

/-! ### The weight of a path -/

/-- The colours in their order: red, green, blue. -/
def dir : Fin 3 → Disp := ![red, green, blue]

theorem dir_up : ∀ c, dir c ∈ up := by decide

/-- The weights of the turns: `μ` to the next colour, `μ̄` to the one before. -/
def turn (μ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b => if b = a then 0 else if b = a + 1 then μ else (starRingEnd ℂ) μ

/-- One step of size `ε`. -/
def stepM (ε : ℝ) (κ : Fin 3 → ℝ) (μ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b => (if b = a then 1 else I * ε * turn μ a b) * cexp (I * ε * κ b)

/-- The turns of a path to the next colour. -/
def rights {n : ℕ} (a : Fin 3) (s : Fin n → Fin 3) : ℕ := (univ.filter fun i : Fin n => s i = (Fin.cons a s : Fin (n + 1) → Fin 3) i.castSucc + 1).card

/-- The turns of a path to the colour before. -/
def lefts {n : ℕ} (a : Fin 3) (s : Fin n → Fin 3) : ℕ := (univ.filter fun i : Fin n => s i = (Fin.cons a s : Fin (n + 1) → Fin 3) i.castSucc + 2).card

/-- **The weight of a path**: `iεμ` for each turn one way, `iεμ̄` for each turn the other way, and the phase of its steps. -/
theorem path_weight (ε : ℝ) (κ : Fin 3 → ℝ) (μ : ℂ) {n : ℕ} (a : Fin 3) (s : Fin n → Fin 3) :
    ∏ i : Fin n, stepM ε κ μ ((Fin.cons a s : Fin (n + 1) → Fin 3) i.castSucc) (s i) =
      (I * ε * μ) ^ rights a s * (I * ε * (starRingEnd ℂ) μ) ^ lefts a s * cexp (I * ε * ∑ i, (κ (s i) : ℂ)) := by
  have h : ∀ x y : Fin 3, stepM ε κ μ x y =
      (if y = x + 1 then I * ε * μ else 1) * (if y = x + 2 then I * ε * (starRingEnd ℂ) μ else 1) * cexp (I * ε * κ y) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [stepM, turn]
  simp only [h, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, rights, lefts]
  rw [← Complex.exp_sum, mul_sum]
  simp only [mul_pow]

/-- With phases read from a wave vector on the crystal, the phase of a path depends only on where it ends. -/
theorem phase_of_place (k : Fin 3 → ℝ) {n : ℕ} (s : Fin n → Fin 3) :
    ∑ i, (∑ l, k l * (dir (s i) l : ℝ)) = ∑ l, k l * ((∑ i, dir (s i)) l : ℤ) := by
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.sum_apply, Int.cast_sum, mul_sum]

/-! ### Many small steps -/

theorem norm_pow_sub_pow_le {A : Type*} [NormedRing A] [NormOneClass A] {a b : A} {M : ℝ} (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ n * M ^ n * ‖a - b‖
  | 0 => by simp
  | n + 1 => by
    have e : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by rw [pow_succ, pow_succ]; noncomm_ring
    have h1 : ‖a ^ n * (a - b)‖ ≤ M ^ n * ‖a - b‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_pow_le a n).trans (pow_le_pow_left₀ (norm_nonneg _) ha n)) (norm_nonneg _))
    have h2 : ‖(a ^ n - b ^ n) * b‖ ≤ n * M ^ n * ‖a - b‖ * M :=
      (norm_mul_le _ _).trans (mul_le_mul (norm_pow_sub_pow_le hM ha hb n) hb (norm_nonneg _) (by positivity))
    have h3 : M ^ n * ‖a - b‖ ≤ M ^ (n + 1) * ‖a - b‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (Nat.le_succ n)) (norm_nonneg _)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    push_cast
    rw [pow_succ] at h3 ⊢
    nlinarith

/-- **`N` steps that are `1 + X/N` to first order make `exp X`.** -/
theorem pow_tendsto_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A] {S : ℕ → A} {X : A}
    (h : Tendsto (fun N : ℕ => (N : ℝ) • (S N - 1)) atTop (𝓝 X)) : Tendsto (fun N : ℕ => S N ^ N) atTop (𝓝 (NormedSpace.exp X)) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  set B : ℕ → A := fun N => NormedSpace.exp ((N : ℝ)⁻¹ • X)
  have hB : Tendsto (fun N : ℕ => (N : ℝ) • (B N - 1)) atTop (𝓝 X) := by
    have hd : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    have hs := (hasDerivAt_iff_tendsto_slope.1 hd).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ), (eventually_gt_atTop 0).mono fun N hN => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]; omega⟩)
    refine hs.congr fun N => ?_
    simp [slope, B]
  set c : ℝ := ‖X‖ + 1
  have hc : 0 ≤ c := by positivity
  -- both are within `exp (c / N)` of `1` in size
  have size : ∀ {T : ℕ → A}, Tendsto (fun N : ℕ => (N : ℝ) • (T N - 1)) atTop (𝓝 X) → ∀ᶠ N : ℕ in atTop, ‖T N‖ ≤ Real.exp (c / N) := by
    intro T hT
    filter_upwards [hT.norm.eventually_lt_const (lt_add_one ‖X‖), eventually_gt_atTop 0] with N h1 hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [norm_smul, Real.norm_natCast] at h1
    have h2 : ‖T N - 1‖ ≤ c / N := by rw [le_div_iff₀ hN', mul_comm]; exact h1.le
    have h3 : ‖T N‖ ≤ ‖T N - 1‖ + 1 := by simpa using norm_add_le (T N - 1) 1
    linarith [Real.add_one_le_exp (c / N)]
  have hdiff : Tendsto (fun N : ℕ => S N ^ N - B N ^ N) atTop (𝓝 0) := by
    have hz : Tendsto (fun N : ℕ => Real.exp c * ‖(N : ℝ) • (S N - 1) - (N : ℝ) • (B N - 1)‖) atTop (𝓝 0) := by
      simpa using ((h.sub hB).norm).const_mul (Real.exp c)
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [size h, size hB, eventually_gt_atTop 0] with N h1 h2 hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine (norm_pow_sub_pow_le (Real.one_le_exp (by positivity)) h1 h2 N).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hN'.ne', ← smul_sub, norm_smul, Real.norm_natCast, sub_sub_sub_cancel_right]
    ring
  have hpow : ∀ᶠ N : ℕ in atTop, B N ^ N = NormedSpace.exp X := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN', one_smul]
  have := hdiff.add (tendsto_const_nhds.congr' (hpow.mono fun _ e => e.symm))
  simpa using this

/-- The energy matrix of coloured light that turns: the phases of the three steps, and the weights of the turns. -/
def energy (κ : Fin 3 → ℝ) (μ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := diagonal (fun c => (κ c : ℂ)) + turn μ

theorem step_deriv (t : ℝ) (κ : Fin 3 → ℝ) (μ : ℂ) (a b : Fin 3) :
    HasDerivAt (fun u : ℝ => stepM (t * u) κ μ a b) ((t * I) * energy κ μ a b) 0 := by
  have hu : HasDerivAt (fun u : ℝ => ((t * u : ℝ) : ℂ)) (t : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul t).ofReal_comp
  have he : HasDerivAt (fun u : ℝ => cexp (I * ((t * u : ℝ) : ℂ) * κ b)) (I * t * κ b) 0 := by
    simpa using ((hu.const_mul I).mul_const (κ b : ℂ)).cexp
  by_cases hab : b = a
  · subst hab
    have : energy κ μ b b = κ b := by simp [energy, turn]
    simp only [stepM, Matrix.of_apply, if_true, one_mul, this]
    exact he.congr_deriv (by ring)
  · have e : energy κ μ a b = turn μ a b := by simp [energy, Matrix.diagonal_apply_ne _ (Ne.symm hab)]
    simp only [stepM, Matrix.of_apply, if_neg hab, e]
    have h1 := ((hu.const_mul I).mul_const (turn μ a b)).mul he
    exact h1.congr_deriv (by simp only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_zero]; ring)

open scoped Matrix.Norms.Operator in
/-- **Many small steps**: `N` steps of size `t/N` tend to `exp(itH)`. -/
theorem many_steps (t : ℝ) (κ : Fin 3 → ℝ) (μ : ℂ) :
    Tendsto (fun N : ℕ => stepM (t / N) κ μ ^ N) atTop (𝓝 (NormedSpace.exp ((t * I : ℂ) • energy κ μ))) := by
  apply pow_tendsto_exp
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  have hs := (hasDerivAt_iff_tendsto_slope.1 (step_deriv t κ μ a b)).comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ), (eventually_gt_atTop 0).mono fun N hN => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]; omega⟩)
  refine hs.congr fun N => ?_
  have h0 : stepM (t * 0) κ μ a b = (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
    simp [stepM, Matrix.one_apply, eq_comm]
  simp only [Function.comp_apply, slope, vsub_eq_sub, sub_zero, inv_inv, h0, div_eq_mul_inv, Matrix.smul_apply, Matrix.sub_apply]

/-- **The sum over all coloured paths, with a cost for each turn**, tends to `exp(itH)` as the steps get small. -/
theorem sum_over_paths (t : ℝ) (κ : Fin 3 → ℝ) (μ : ℂ) (v : Fin 3 → ℂ) (a : Fin 3) :
    Tendsto (fun N : ℕ => ∑ s : Fin N → Fin 3, (I * ((t / N : ℝ) : ℂ) * μ) ^ rights a s * (I * ((t / N : ℝ) : ℂ) * (starRingEnd ℂ) μ) ^ lefts a s *
        cexp (I * ((t / N : ℝ) : ℂ) * ∑ i, (κ (s i) : ℂ)) * v ((Fin.cons a s : Fin (N + 1) → Fin 3) (Fin.last N))) atTop
      (𝓝 ((NormedSpace.exp ((t * I : ℂ) • energy κ μ) *ᵥ v) a)) := by
  have hc : Continuous fun M : Matrix (Fin 3) (Fin 3) ℂ => (M *ᵥ v) a := by
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem a j).mul continuous_const
  refine ((hc.tendsto _).comp (many_steps t κ μ)).congr fun N => ?_
  simp only [Function.comp_apply]
  rw [path_sum]
  exact sum_congr rfl fun s _ => by rw [path_weight]

/-! ### The three colour waves -/

/-- The third of a turn, `ω = −½ + (√3/2) i`. -/
def om : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem sq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem om_sq : om ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  have h := sq3
  rw [pow_two]
  apply Complex.ext <;> simp [om] <;> nlinarith

theorem om_conj : (starRingEnd ℂ) om = om ^ 2 := by rw [om_sq]; apply Complex.ext <;> simp [om]

theorem om_sum : 1 + om + om ^ 2 = 0 := by rw [om_sq]; apply Complex.ext <;> simp [om]; norm_num

theorem om_cube : om ^ 3 = 1 := by linear_combination (om - 1) * om_sum

/-- The colour wave `(1, ωʲ, ω²ʲ)`. -/
def wave (j : ℕ) : Fin 3 → ℂ := ![1, om ^ j, om ^ (2 * j)]

/-- The energy at rest of the wave `j`: `2 Re(μ ωʲ)`. -/
def restE (μ : ℂ) (j : ℕ) : ℝ := 2 * (μ * om ^ j).re

/-- The momentum, from the phases of the three steps. -/
def mom (κ : Fin 3 → ℝ) : ℂ := (κ 0 + κ 1 * om ^ 2 + κ 2 * om) / 3

theorem mom_conj (κ : Fin 3 → ℝ) : (starRingEnd ℂ) (mom κ) = (κ 0 + κ 1 * om + κ 2 * om ^ 2) / 3 := by
  have h2 : (starRingEnd ℂ) (om ^ 2) = om := by rw [map_pow, om_conj]; linear_combination om * om_cube
  simp only [mom, map_div₀, map_add, map_mul, conj_ofReal, h2, om_conj, map_ofNat]

theorem restE_cast (μ : ℂ) (j : ℕ) : (restE μ j : ℂ) = μ * om ^ j + (starRingEnd ℂ) μ * om ^ (2 * j) := by
  have h := Complex.add_conj (μ * om ^ j)
  rw [map_mul, map_pow, om_conj, ← pow_mul] at h
  rw [restE, ← h]

theorem wave_eq (j : ℕ) : wave j = ![1, om ^ j, (om ^ j) ^ 2] := by rw [wave, mul_comm 2 j, pow_mul]

theorem energy_eq (κ : Fin 3 → ℝ) (μ : ℂ) :
    energy κ μ = !![(κ 0 : ℂ), μ, (starRingEnd ℂ) μ; (starRingEnd ℂ) μ, (κ 1 : ℂ), μ; μ, (starRingEnd ℂ) μ, (κ 2 : ℂ)] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [energy, turn]

/-- **The energy on the colour waves**: each wave keeps itself with the energy `E_j`, and the momentum takes it to the other two. -/
theorem wave_step {κ : Fin 3 → ℝ} (hκ : κ 0 + κ 1 + κ 2 = 0) (μ : ℂ) (j : ℕ) :
    energy κ μ *ᵥ wave j = (restE μ j : ℂ) • wave j + mom κ • wave (j + 1) + (starRingEnd ℂ) (mom κ) • wave (j + 2) := by
  have hz : (om ^ j) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, om_cube, one_pow]
  have h2 : (κ 2 : ℂ) = -κ 0 - κ 1 := by
    have : κ 2 = -κ 0 - κ 1 := by linarith
    rw [this]; push_cast; ring
  have hs := om_sum
  rw [mom_conj, restE_cast, mom, energy_eq, wave_eq, wave_eq, wave_eq, pow_add, pow_add, pow_one, mul_comm 2 j, pow_mul, h2]
  generalize om ^ j = z at hz ⊢
  generalize (starRingEnd ℂ) μ = ν
  generalize om = o at hs ⊢
  generalize (κ 0 : ℂ) = p
  generalize (κ 1 : ℂ) = q
  ext c
  fin_cases c
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (p / 3) * hs
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (-ν) * hz + z * (p * (o * (o - 1)) + q * (o ^ 2 - 3 * o + 3)) / 3 * hs
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (-(μ + ν * z)) * hz - z ^ 2 * (p * (-o ^ 4 + o ^ 3 + o ^ 2 - 3 * o + 3) + q * (-o ^ 4 + 2 * o ^ 3 - 3 * o + 3)) / 3 * hs

/-- **At rest the energies are the three `E_j`.** -/
theorem rest_energies (μ : ℂ) (j : ℕ) : energy 0 μ *ᵥ wave j = (restE μ j : ℂ) • wave j := by
  have h := wave_step (κ := 0) (by simp) μ j
  simpa [mom] using h

theorem restE_zero (μ : ℂ) : restE μ 0 = 2 * μ.re := by simp [restE]
theorem restE_one (μ : ℂ) : restE μ 1 = -μ.re - √3 * μ.im := by simp [restE, om]; ring
theorem restE_two (μ : ℂ) : restE μ 2 = -μ.re + √3 * μ.im := by simp [restE, om_sq]; ring

theorem im_cube (μ : ℂ) : (μ ^ 3).im = 3 * μ.re ^ 2 * μ.im - μ.im ^ 3 := by simp [pow_succ]; ring
theorem re_cube (μ : ℂ) : (μ ^ 3).re = μ.re ^ 3 - 3 * μ.re * μ.im ^ 2 := by simp [pow_succ]; ring

/-- **The three gaps multiply to the hand of one round**: `μ³` is the weight of going once through the three colours. -/
theorem loop_product (μ : ℂ) :
    (restE μ 0 - restE μ 1) * (restE μ 1 - restE μ 2) * (restE μ 2 - restE μ 0) = 6 * √3 * (μ ^ 3).im := by
  rw [restE_zero, restE_one, restE_two, im_cube]
  linear_combination (-2 * √3 * μ.im ^ 3) * sq3

/-- **The phase of the round closes exactly when two waves have the same energy.** -/
theorem closes_iff (μ : ℂ) : (μ ^ 3).im = 0 ↔ restE μ 0 = restE μ 1 ∨ restE μ 1 = restE μ 2 ∨ restE μ 2 = restE μ 0 := by
  have h := loop_product μ
  have h3 : (6 * √3 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h0
    rw [h0, mul_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at h
    tauto
  · intro h0
    have : (restE μ 0 - restE μ 1) * (restE μ 1 - restE μ 2) * (restE μ 2 - restE μ 0) = 0 := by
      rcases h0 with e | e | e <;> rw [e] <;> ring
    rw [this] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h3

/-- **With a fair cost the pair has no mass**: if turning either way has the same weight, waves 1 and 2 have the same energy. -/
theorem fair_turns_no_mass {μ : ℂ} (h : (starRingEnd ℂ) μ = μ) : restE μ 1 = restE μ 2 := by
  have : μ.im = 0 := Complex.conj_eq_iff_im.1 h
  rw [restE_one, restE_two, this]; ring

/-- **The mass from the phase of the round**: with turns of size `m` and the phase `Φ` for going once through the three colours, half the gap of
waves 1 and 2 is `√3 · m · sin(Φ/3)`. -/
theorem mass_of_phase (m Φ : ℝ) : ((m : ℂ) * cexp ((Φ / 3 : ℝ) * I)) ^ 3 = (m : ℂ) ^ 3 * cexp (Φ * I) ∧
    (restE ((m : ℂ) * cexp ((Φ / 3 : ℝ) * I)) 2 - restE ((m : ℂ) * cexp ((Φ / 3 : ℝ) * I)) 1) / 2 = √3 * (m * Real.sin (Φ / 3)) := by
  constructor
  · rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast; ring
  · rw [restE_one, restE_two, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; ring

/-- Exchanging the two ways to turn exchanges waves 1 and 2. -/
theorem mirror (μ : ℂ) : restE ((starRingEnd ℂ) μ) 0 = restE μ 0 ∧ restE ((starRingEnd ℂ) μ) 1 = restE μ 2 ∧
    restE ((starRingEnd ℂ) μ) 2 = restE μ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [restE_zero, restE_one, restE_two, conj_re, conj_im] <;> ring

/-! ### The pair is Dirac's equation -/

/-- What `H` does on waves 1 and 2, by `wave_step`, without the third wave. -/
def pair (κ : Fin 3 → ℝ) (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![(restE μ 1 : ℂ), (starRingEnd ℂ) (mom κ); mom κ, (restE μ 2 : ℂ)]

/-- **The pair is Dirac's equation in two space dimensions**, with the mass `√3 · Im μ` and the momentum `K`: from its centre `−Re μ`, the block
is `(−m, K̄; K, m)`, and its square is `m² + |K|²`. -/
theorem pair_is_dirac (κ : Fin 3 → ℝ) (μ : ℂ) :
    pair κ μ + (μ.re : ℂ) • 1 = !![((-(√3 * μ.im) : ℝ) : ℂ), (starRingEnd ℂ) (mom κ); mom κ, ((√3 * μ.im : ℝ) : ℂ)] ∧
      (pair κ μ + (μ.re : ℂ) • 1) ^ 2 = ((3 * μ.im ^ 2 + ‖mom κ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  have e : pair κ μ + (μ.re : ℂ) • 1 = !![((-(√3 * μ.im) : ℝ) : ℂ), (starRingEnd ℂ) (mom κ); mom κ, ((√3 * μ.im : ℝ) : ℂ)] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [pair, restE_one, restE_two]
    ring
  refine ⟨e, ?_⟩
  have hn : (starRingEnd ℂ) (mom κ) * mom κ = ((‖mom κ‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by exact_mod_cast congrArg ((↑) : ℝ → ℂ) sq3
  rw [e, pow_two]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · push_cast at hn; linear_combination hn + (μ.im : ℂ) ^ 2 * h3
  · ring
  · ring
  · push_cast at hn; linear_combination hn + (μ.im : ℂ) ^ 2 * h3

/-- The phase of each step, from the momentum. -/
theorem kappa_eq {κ : Fin 3 → ℝ} (hκ : κ 0 + κ 1 + κ 2 = 0) (c : Fin 3) : κ c = 2 * (mom κ * om ^ (c : ℕ)).re := by
  have h2 : κ 2 = -κ 0 - κ 1 := by linarith
  have h := sq3
  fin_cases c <;> simp [mom, om_sq, h2] <;> simp [om]
  · ring
  · linear_combination (-(2 * κ 1 + κ 0) / 6) * h
  · linear_combination ((2 * κ 1 + κ 0) / 6) * h

/-- **The pair's limiting speed is half of light's**: at the momentum `K` no colour of light has more energy than `2|K|`, and along a colour's own
direction light has all of it, where the pair without mass has `|K|`. -/
theorem half_speed : (∀ {κ : Fin 3 → ℝ}, κ 0 + κ 1 + κ 2 = 0 → ∀ c, |κ c| ≤ 2 * ‖mom κ‖) ∧
    ∀ k : ℝ, 0 ≤ k → ∃ κ : Fin 3 → ℝ, κ 0 + κ 1 + κ 2 = 0 ∧ ‖mom κ‖ = k ∧ κ 0 = 2 * k := by
  constructor
  · intro κ hκ c
    have h1 : ‖om‖ = 1 := by
      have : ‖om‖ ^ 3 = 1 := by rw [← norm_pow, om_cube, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
    rw [kappa_eq hκ c, abs_mul, abs_two]
    have h2 := Complex.abs_re_le_norm (mom κ * om ^ (c : ℕ))
    rw [norm_mul, norm_pow, h1, one_pow, mul_one] at h2
    linarith
  · intro k hk
    refine ⟨![2 * k, -k, -k], by simp; ring, ?_, rfl⟩
    have : mom ![2 * k, -k, -k] = (k : ℂ) := by
      simp only [mom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      linear_combination (-(k : ℂ) / 3) * om_sum
    rw [this, Complex.norm_real, Real.norm_of_nonneg hk]

/-! ### The exact energies -/

/-- **The energies are the roots of a cubic.** -/
theorem mass_shell {κ : Fin 3 → ℝ} (hκ : κ 0 + κ 1 + κ 2 = 0) (μ : ℂ) (x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - energy κ μ).det =
      ((x ^ 3 - (3 * normSq μ + (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2) / 2) * x - (2 * (μ ^ 3).re + κ 0 * κ 1 * κ 2) : ℝ) : ℂ) := by
  have hn : (normSq μ : ℂ) = μ * (starRingEnd ℂ) μ := (Complex.mul_conj μ).symm
  have hr : ((2 * (μ ^ 3).re : ℝ) : ℂ) = μ ^ 3 + ((starRingEnd ℂ) μ) ^ 3 := by rw [← map_pow, Complex.add_conj]
  have h2 : (κ 2 : ℂ) = -κ 0 - κ 1 := by
    have : κ 2 = -κ 0 - κ 1 := by linarith
    rw [this]; push_cast; ring
  push_cast at hr ⊢
  rw [Matrix.det_fin_three, hn, hr, h2]
  simp [energy, turn, h2]
  ring

theorem norm_mom {κ : Fin 3 → ℝ} (hκ : κ 0 + κ 1 + κ 2 = 0) : ‖mom κ‖ ^ 2 = (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2) / 6 := by
  have h2 : κ 2 = -κ 0 - κ 1 := by linarith
  have h := sq3
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [mom, om_sq, h2]
  simp [om]
  nlinarith

theorem mom_cube {κ : Fin 3 → ℝ} (hκ : κ 0 + κ 1 + κ 2 = 0) : 2 * (mom κ ^ 3).re = κ 0 * κ 1 * κ 2 := by
  have h2 : κ 2 = -κ 0 - κ 1 := by linarith
  have h := sq3
  rw [re_cube]
  simp [mom, om_sq, h2]
  simp [om]
  linear_combination (-(κ 0 * (2 * κ 1 + κ 0) ^ 2) / 12) * h

/-- **The same from the pair's centre**, `y = x + Re μ`: Dirac's relation on the left, and on the right what the third wave adds. -/
theorem mass_shell_pair {κ : Fin 3 → ℝ} (hκ : κ 0 + κ 1 + κ 2 = 0) {μ : ℂ} {x : ℝ}
    (hx : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - energy κ μ).det = 0) :
    (x - restE μ 0) * ((x + μ.re) ^ 2 - (3 * μ.im ^ 2 + ‖mom κ‖ ^ 2)) = 2 * ‖mom κ‖ ^ 2 * (x + μ.re) + 2 * (mom κ ^ 3).re := by
  rw [mass_shell hκ] at hx
  have h : x ^ 3 - (3 * normSq μ + (κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2) / 2) * x - (2 * (μ ^ 3).re + κ 0 * κ 1 * κ 2) = 0 := by exact_mod_cast hx
  rw [mom_cube hκ, norm_mom hκ, restE_zero]
  rw [Complex.normSq_apply, re_cube] at h
  linear_combination h

/-- **Dirac's relation holds up to third order in the momentum**, for every energy of `H` away from the third wave's. -/
theorem dirac_error {κ : Fin 3 → ℝ} (hκ : κ 0 + κ 1 + κ 2 = 0) {μ : ℂ} {x : ℝ}
    (hx : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - energy κ μ).det = 0) :
    |x - restE μ 0| * |(x + μ.re) ^ 2 - (3 * μ.im ^ 2 + ‖mom κ‖ ^ 2)| ≤ 2 * ‖mom κ‖ ^ 2 * (|x + μ.re| + ‖mom κ‖) := by
  rw [← abs_mul, mass_shell_pair hκ hx]
  have h1 : |(mom κ ^ 3).re| ≤ ‖mom κ‖ ^ 3 := by rw [← norm_pow]; exact Complex.abs_re_le_norm _
  calc |2 * ‖mom κ‖ ^ 2 * (x + μ.re) + 2 * (mom κ ^ 3).re| ≤ |2 * ‖mom κ‖ ^ 2 * (x + μ.re)| + |2 * (mom κ ^ 3).re| := abs_add_le _ _
    _ = 2 * ‖mom κ‖ ^ 2 * |x + μ.re| + 2 * |(mom κ ^ 3).re| := by
      have e1 : |2 * ‖mom κ‖ ^ 2 * (x + μ.re)| = 2 * ‖mom κ‖ ^ 2 * |x + μ.re| := by
        rw [abs_mul (2 * ‖mom κ‖ ^ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖mom κ‖ ^ 2)]
      have e2 : |2 * (mom κ ^ 3).re| = 2 * |(mom κ ^ 3).re| := by rw [abs_mul, abs_two]
      rw [e1, e2]
    _ ≤ _ := by nlinarith

end RH.TurnCost
