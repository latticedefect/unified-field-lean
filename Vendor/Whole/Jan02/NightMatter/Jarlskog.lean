import Vendor.Whole.Dec30.MassRule.TurnHand

/-!
# Two families have no hand, three do: Jarlskog's invariant on the three colour waves

Plan: `dag/plans/2027-01-01_derivation_chain_work_list.md`, C 14 ("a CP-odd invariant vanishes for two families and not for three, beside `RH.TurnCost.loop_product`").

**Whose theorem it is.** That a mixing of two families can be made real and one of three cannot is Kobayashi and Maskawa's (1973); the number that measures it, and the determinant of the commutator of the two mass matrices, are Jarlskog's (1985). Neither was in the tree
or in Mathlib.

**What is ours.** The tree's three waves, which carry the number `1/(6√3)`, and the use of `RH.TurnCost.loop_product`: the phase of one round through the colours is the product of the three differences of level.

**What the tree had**, used by name: `turn`, `restE`, `loop_product`, `rest_energies` (`RH.TurnCost`); `waves`, `waves_inv`, `energy_zero` (`RH.TurnHand`).

* `hand V a b i j`: the imaginary part of `V_ai V_bj V̄_aj V̄_bi`. **`hand_phases`**: it does not change when every row and every column is given a phase of its own. So no choice of the phases of the fields removes it.
* **`two_none`**: for every unitary `2 × 2` matrix it is zero.
* `mix`: the three waves, each of length one, as columns. `mix_unitary`; **`mix_turns`**: it takes the colours to the waves that `turn μ` keeps, for every `μ`. **`three_do`**: its hand is `1/(6√3)`.
* **`commutator_det`**: let one mass matrix be diagonal in the colours, `D = diag(d₀, d₁, d₂)`, and the other be `turn μ`, with the levels `E_j`. Then `det(D · turn μ − turn μ · D) = 2i · hand(mix) · ∏(dᵢ − dⱼ) · ∏(Eᵢ − Eⱼ)`.
* **`no_hand_iff`**: so that determinant is zero exactly when two of the `d` agree or two of the `E` agree. `turns_commute`: two turns have the same waves, and no hand between them.

**What it teaches.** A hand that no choice of phases removes needs three families. Here it is the same hand that gives the pair its mass: the phase with which light comes back after red, green and blue.

**What it is not.** A statement about the measured mixing matrix. The thesis's `J = 3.19 × 10⁻⁵` (§7.6) is a fit and stays one. Which mass matrix of nature is diagonal in the colours, if any, is put in. That `1/(6√3)` is the largest hand three families can have is known and is not proved here.

**Triviality check.** `two_none` is one line of orthogonality. `commutator_det` is a `3 × 3` determinant whose diagonal is zero. The content is that the phase in it is `loop_product`'s.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.Jarlskog

open Matrix Complex RH.TurnCost RH.TurnHand

/-! ## The number -/

section number
variable {ι κ : Type*}

/-- **Jarlskog's number** of two rows and two columns: the imaginary part of `V_ai V_bj V̄_aj V̄_bi`. -/
def hand (V : Matrix ι κ ℂ) (a b : ι) (i j : κ) : ℝ :=
  (V a i * V b j * (starRingEnd ℂ) (V a j) * (starRingEnd ℂ) (V b i)).im

theorem unit_phase {z : ℂ} (h : ‖z‖ = 1) : z * (starRingEnd ℂ) z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num

/-- **The phases of the fields do not change it.** -/
theorem hand_phases (V : Matrix ι κ ℂ) {p : ι → ℂ} {r : κ → ℂ} (hp : ∀ a, ‖p a‖ = 1) (hr : ∀ i, ‖r i‖ = 1) (a b : ι) (i j : κ) :
    hand (Matrix.of fun a i => p a * V a i * r i) a b i j = hand V a b i j := by
  unfold hand
  congr 1
  simp only [Matrix.of_apply, map_mul]
  have h1 := unit_phase (hp a)
  have h2 := unit_phase (hp b)
  have h3 := unit_phase (hr i)
  have h4 := unit_phase (hr j)
  calc _ = V a i * V b j * (starRingEnd ℂ) (V a j) * (starRingEnd ℂ) (V b i) *
        ((p a * (starRingEnd ℂ) (p a)) * (p b * (starRingEnd ℂ) (p b)) * (r i * (starRingEnd ℂ) (r i)) * (r j * (starRingEnd ℂ) (r j))) := by ring
    _ = _ := by rw [h1, h2, h3, h4]; ring

end number

/-! ## Two families -/

/-- **Two families have no hand**: every unitary `2 × 2` matrix has the number zero. -/
theorem two_none {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ unitaryGroup (Fin 2) ℂ) (a b i j : Fin 2) : hand V a b i j = 0 := by
  have h := mem_unitaryGroup_iff.1 hV
  have real : ∀ z : ℂ, (z * (starRingEnd ℂ) z).im = 0 := fun z => by rw [Complex.mul_conj, Complex.ofReal_im]
  unfold hand
  by_cases hab : a = b
  · subst hab
    rw [show V a i * V a j * (starRingEnd ℂ) (V a j) * (starRingEnd ℂ) (V a i) = (V a i * V a j) * (starRingEnd ℂ) (V a i * V a j) by rw [map_mul]; ring]
    exact real _
  by_cases hij : i = j
  · subst hij
    rw [show V a i * V b i * (starRingEnd ℂ) (V a i) * (starRingEnd ℂ) (V b i) = (V a i * V b i) * (starRingEnd ℂ) (V a i * V b i) by rw [map_mul]; ring]
    exact real _
  have o : V a i * (starRingEnd ℂ) (V b i) + V a j * (starRingEnd ℂ) (V b j) = 0 := by
    have e := congrFun (congrFun h a) b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne hab] at e
    simp only [Matrix.star_apply] at e
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact e | (rw [add_comm]; exact e)
  have c : (starRingEnd ℂ) (V a j) * V b j = -((starRingEnd ℂ) (V a i) * V b i) := by
    have e := congrArg (starRingEnd ℂ) o
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at e
    linear_combination e
  rw [show V a i * V b j * (starRingEnd ℂ) (V a j) * (starRingEnd ℂ) (V b i) = -((V a i * (starRingEnd ℂ) (V b i)) * (starRingEnd ℂ) (V a i * (starRingEnd ℂ) (V b i))) by
    rw [map_mul, Complex.conj_conj]; linear_combination (V a i * (starRingEnd ℂ) (V b i)) * c]
  rw [Complex.neg_im, real, neg_zero]

/-! ## Three families: the colours and the waves -/

theorem conj_om : (starRingEnd ℂ) om = om ^ 2 := by
  rw [om_sq]; apply Complex.ext <;> simp [om]

/-- **The mixing of the three colours into the three waves**: the waves, each of length one, as columns. -/
def mix : Matrix (Fin 3) (Fin 3) ℂ := ((1 / √3 : ℝ) : ℂ) • waves

theorem waves_star : star waves = (3 : ℂ) • wavesInv := by
  obtain ⟨p2, p3, p4, p5, p6, p7, p8⟩ := root_powers om_sum
  have h := conj_om
  ext a b
  rw [Matrix.star_apply, ← starRingEnd_apply]
  fin_cases a <;> fin_cases b <;> simp [waves, wavesInv, h, ← pow_mul] <;> simp only [p2, p3, p4, p5, p6, p7, p8]

theorem mix_unitary : mix ∈ unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff, mix, star_smul, waves_star, smul_mul_smul_comm, mul_smul_comm, waves_inv.1, smul_smul]
  have s : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e : ((1 / √3 : ℝ) : ℂ) * star ((1 / √3 : ℝ) : ℂ) * 3 = 1 := by
    rw [← starRingEnd_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, s]; norm_num
  rw [e, one_smul]

theorem waves_col (a b : Fin 3) : waves a b = RH.TurnCost.wave b a := by
  fin_cases a <;> fin_cases b <;> simp [waves, RH.TurnCost.wave]

/-- **It takes the colours to the waves that a turn keeps**, whatever the weight `μ` of a turn is. -/
theorem mix_turns (μ : ℂ) : turn μ * mix = mix * diagonal fun j : Fin 3 => ((restE μ j : ℝ) : ℂ) := by
  have h : turn μ * waves = waves * diagonal fun j : Fin 3 => ((restE μ j : ℝ) : ℂ) := by
    ext a b
    have e := congrFun (rest_energies μ b) a
    rw [energy_zero] at e
    rw [Matrix.mul_diagonal, waves_col, mul_comm]
    have l : (turn μ * waves) a b = (turn μ *ᵥ RH.TurnCost.wave b) a := by
      rw [Matrix.mul_apply, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun c _ => by rw [waves_col]
    rw [l, e]; rfl
  rw [mix, mul_smul_comm, h, smul_mul_assoc]

/-- **Three families do have a hand**: that of the three waves is `1/(6√3)`. -/
theorem three_do : hand mix 0 1 0 1 = 1 / (6 * √3) := by
  have s : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have s0 : (√3 : ℝ) ≠ 0 := by positivity
  have e : mix 0 0 * mix 1 1 * (starRingEnd ℂ) (mix 0 1) * (starRingEnd ℂ) (mix 1 0) = (((1 / √3) ^ 4 : ℝ) : ℂ) * om := by
    simp only [mix, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    simp [waves]; ring
  have q : (1 / √3) ^ 4 = (1 / 9 : ℝ) := by
    rw [div_pow, one_pow, show (√3 : ℝ) ^ 4 = (√3 * √3) * (√3 * √3) by ring, s]; norm_num
  rw [hand, e, Complex.im_ofReal_mul, q]
  have i : om.im = √3 / 2 := by simp [om]
  rw [i]
  field_simp
  nlinarith

/-! ## The commutator of the two mass matrices -/

/-- Its determinant is the three differences of the `d` times the weight of one round less its mirror. -/
theorem commutator_round (d : Fin 3 → ℝ) (μ : ℂ) :
    let D : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun i => (d i : ℂ)
    (D * turn μ - turn μ * D).det = ((d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0) : ℝ) * (μ ^ 3 - (starRingEnd ℂ) (μ ^ 3)) := by
  intro D
  have e : D * turn μ - turn μ * D = Matrix.of fun a b => ((d a : ℂ) - d b) * turn μ a b := by
    ext a b
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]; ring
  rw [e, det_fin_three, map_pow]
  simp [turn]
  ring

/-- **Jarlskog's determinant on the crystal**: `2i`, times the hand of the three waves, times the three differences of the one mass matrix, times those of the other. -/
theorem commutator_det (d : Fin 3 → ℝ) (μ : ℂ) :
    let D : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun i => (d i : ℂ)
    (D * turn μ - turn μ * D).det = 2 * I * ((hand mix 0 1 0 1 * ((d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0)) *
      ((restE μ 0 - restE μ 1) * (restE μ 1 - restE μ 2) * (restE μ 2 - restE μ 0)) : ℝ) : ℂ) := by
  intro D
  have h := commutator_round d μ
  simp only at h
  rw [h, Complex.sub_conj, loop_product, three_do]
  have s0 : (√3 : ℝ) ≠ 0 := by positivity
  have r : 1 / (6 * √3) * ((d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0)) * (6 * √3 * (μ ^ 3).im) = (d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0) * (μ ^ 3).im := by
    field_simp
  rw [r]
  push_cast
  ring

/-- **When there is no hand**: exactly if two masses of the one matrix agree, or two of the other. -/
theorem no_hand_iff (d : Fin 3 → ℝ) (μ : ℂ) :
    let D : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun i => (d i : ℂ)
    (D * turn μ - turn μ * D).det = 0 ↔ (d 0 = d 1 ∨ d 1 = d 2 ∨ d 2 = d 0) ∨ restE μ 0 = restE μ 1 ∨ restE μ 1 = restE μ 2 ∨ restE μ 2 = restE μ 0 := by
  intro D
  have h := commutator_det d μ
  simp only at h
  have j : hand mix 0 1 0 1 ≠ 0 := by rw [three_do]; positivity
  have i2 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [h, mul_eq_zero, or_iff_right i2, Complex.ofReal_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right j]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-- **Between two turns there is no hand**: they have the same waves. -/
theorem turns_commute (μ ν : ℂ) : turn μ * turn ν = turn ν * turn μ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [turn, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end RH.NightMatter.Jarlskog

end

#print axioms RH.NightMatter.Jarlskog.hand_phases
#print axioms RH.NightMatter.Jarlskog.two_none
#print axioms RH.NightMatter.Jarlskog.mix_unitary
#print axioms RH.NightMatter.Jarlskog.mix_turns
#print axioms RH.NightMatter.Jarlskog.three_do
#print axioms RH.NightMatter.Jarlskog.commutator_det
#print axioms RH.NightMatter.Jarlskog.no_hand_iff
#print axioms RH.NightMatter.Jarlskog.turns_commute
