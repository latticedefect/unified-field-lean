import Vendor.Whole.Jan01.Pauli.Stable
import Vendor.Whole.Jan01.ShrinkingPair.HowOften

/-!
# The full sea, by proof: how many electrons a field lifts out of it

Tom, 2027-01-02: "so how could you push and connect and prove and force things", and "Yes, go". `HowOften.lean` put in that the electron's lower levels are full, that each electron that comes up is one pair, and that each wave is for itself. Here the many electrons are one wave, and the three are theorems.

* **The sea is full.** `RH.Pauli.electron_is_anti`: if electrons could share a state their energy would have no floor; as they cannot, the least energy is that of the full sea. **`one_sea`**: and there is only one wave with that energy.
* `above`, `noneAbove`: in a wave of many electrons, the mean number of them in the levels of `P`, and the chance that none is there. **`above_slater`**, **`none_slater`**: for electrons in given states the first is the sum of their chances, and the second the product of what they miss.
* `seaWave`: Dirac's waves that start below, two for each momentum (`sea_law`, `sea_starts_below`, `sea_orth`): they fill the lower levels, which have room for no more (`ElectronWave.two_turns`).
* **`lifted`**: in the field that pulls with the force `ε`, of the full sea at any list of momenta the mean number of electrons above goes to `Σ 2 · e^(−π(m² + p₁² + p₂²)/ε)`. **`places_left`**: as many places are empty below. **`none_lifted`**: the chance that none is above goes to the product of `(1 − e^(−π(m² + p₁² + p₂²)/ε))²`.

So the sums of `HowOften.made` and `HowOften.quiet` are, for every list of momenta, what the sea itself does.

**What it teaches.** That exchange changes the sign does three things at once: it fills the sea, it makes each wave bring one pair or none, and it makes the waves independent of each other.

**Put in.** That the electrons do not act on each other: each goes by Dirac's equation in the field. That the sea at each momentum is the full one when the two levels are far apart.

**Triviality check.** The overlap of two determinants is the determinant of the overlaps. The rest is `OneWave.chance`. New in the tree: the sea in a field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.FullSea

open Complex Filter Topology Matrix Finset Equiv RH.Pauli RH.ShrinkingPair.OneWave RH.ShrinkingPair.ElectronWave

/-! ## 1. There is one sea -/

section one
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → ℝ} {n : ℕ}

/-- In a wave of the least energy the filled levels are those below zero, each once. -/
theorem filled (he : ∀ i, e i ≠ 0) {Ψ : (Fin n → ι) → ℂ} (ha : Anti Ψ) (hE : ∀ x, ((∑ j, e (x j) : ℝ) : ℂ) * Ψ x = ((∑ i, min (e i) 0 : ℝ) : ℂ) * Ψ x) {x : Fin n → ι} (hx : Ψ x ≠ 0) :
    Function.Injective x ∧ univ.image x = univ.filter fun i => e i < 0 := by
  have inj : Function.Injective x := fun i j hij => by
    by_contra hne
    exact hx (no_two_alike ha hne hij)
  refine ⟨inj, ?_⟩
  have h1 : ∑ i ∈ univ.image x, e i = ∑ i, min (e i) 0 := by
    rw [Finset.sum_image fun i _ j _ h => inj h]
    exact_mod_cast mul_right_cancel₀ hx (hE x)
  have h2 : ∑ i, ((if i ∈ univ.image x then e i else 0) - min (e i) 0) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, h1, sub_self]
  have h3 : ∀ i, 0 ≤ (if i ∈ univ.image x then e i else 0) - min (e i) 0 := fun i => by
    split_ifs
    · exact sub_nonneg.2 (min_le_left _ _)
    · exact sub_nonneg.2 (min_le_right _ _)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h3 i).1 h2
  ext i
  have h5 := h4 i (Finset.mem_univ i)
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  constructor
  · intro hi
    rw [if_pos hi] at h5
    rcases lt_or_gt_of_ne (he i) with h | h
    · exact h
    · rw [min_eq_right h.le, sub_zero] at h5; exact absurd h5 (he i)
  · intro hi
    by_contra hn
    rw [if_neg hn, min_eq_left hi.le, zero_sub, neg_eq_zero] at h5
    exact he i h5

/-- **There is only one sea**: with no level at zero, two waves of the least energy are multiples of each other. -/
theorem one_sea (he : ∀ i, e i ≠ 0) {Ψ Ψ' : (Fin n → ι) → ℂ} (h0 : Ψ ≠ 0) (ha : Anti Ψ) (ha' : Anti Ψ') (hE : ∀ x, ((∑ j, e (x j) : ℝ) : ℂ) * Ψ x = ((∑ i, min (e i) 0 : ℝ) : ℂ) * Ψ x)
    (hE' : ∀ x, ((∑ j, e (x j) : ℝ) : ℂ) * Ψ' x = ((∑ i, min (e i) 0 : ℝ) : ℂ) * Ψ' x) : ∃ z : ℂ, Ψ' = fun x => z * Ψ x := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have hy : Ψ y ≠ 0 := hy
  obtain ⟨iy, sy⟩ := filled he ha hE hy
  have turn : ∀ x : Fin n → ι, Function.Injective x → univ.image x = univ.filter (fun i => e i < 0) → ∃ σ : Perm (Fin n), x = y ∘ σ := fun x ix sx => by
    have mem : ∀ j, ∃ k, y k = x j := fun j => by
      have : x j ∈ univ.image y := by rw [sy, ← sx]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.1 this
      exact ⟨k, hk⟩
    choose f hf using mem
    have inj : Function.Injective f := fun i j hij => ix (by rw [← hf, ← hf, hij])
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), funext fun j => (hf j).symm⟩
  refine ⟨Ψ' y / Ψ y, funext fun x => ?_⟩
  by_cases hx : Ψ x = 0
  · rw [hx, mul_zero]
    by_contra hx'
    obtain ⟨ix, sx⟩ := filled he ha' hE' hx'
    obtain ⟨σ, rfl⟩ := turn x ix sx
    rw [ha σ y] at hx
    rcases mul_eq_zero.1 hx with h | h
    · rcases Int.units_eq_one_or (Perm.sign σ) with h1 | h1 <;> rw [h1] at h <;> norm_num at h
    · exact hy h
  · obtain ⟨ix, sx⟩ := filled he ha hE hx
    obtain ⟨σ, rfl⟩ := turn x ix sx
    rw [ha' σ y, ha σ y]; field_simp

end one

/-! ## 2. Many electrons as one wave -/

section many
variable {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}

/-- The overlap of two states. -/
def common (φ ψ : X → ℂ) : ℂ := ∑ x, star (φ x) * ψ x

/-- How much of a wave there is. -/
def whole (Ψ : (Fin N → X) → ℂ) : ℝ := ∑ x, ‖Ψ x‖ ^ 2

/-- The wave of many electrons, where the state may depend on the electron's number. -/
def table (χ : Fin N → Fin N → X → ℂ) (x : Fin N → X) : ℂ := (of fun i j => χ j i (x j)).det

theorem slater_table (φ : Fin N → X → ℂ) : slater φ = table fun _ => φ := rfl

/-- **The overlap of two determinants.** -/
theorem overlap (ξ χ : Fin N → Fin N → X → ℂ) : ∑ x, star (table ξ x) * table χ x = ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N), ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * ∏ j, common (ξ j (σ j)) (χ j (τ j)) := by
  have e : ∀ x, star (table ξ x) * table χ x = ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N), ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * ∏ j, star (ξ j (σ j) (x j)) * χ j (τ j) (x j) := fun x => by
    rw [table, table, det_apply', det_apply', star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib, star_mul', star_prod]
    simp only [of_apply, star_intCast]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [common]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem whole_eq (Ψ : (Fin N → X) → ℂ) : ((whole Ψ : ℝ) : ℂ) = ∑ x, star (Ψ x) * Ψ x := by
  rw [whole]; push_cast
  exact Finset.sum_congr rfl fun x _ => by rw [star_def, conj_mul']

/-- Two orders that agree off one place are one. -/
theorem perm_eq {σ τ : Perm (Fin N)} (j : Fin N) (h : ∀ k, k ≠ j → σ k = τ k) : σ = τ := by
  refine Equiv.ext fun k => ?_
  by_cases hk : k = j
  · subst hk
    by_contra hne
    obtain ⟨i, hi⟩ := τ.surjective (σ k)
    have hik : i ≠ k := fun hik => hne (by rw [← hi, hik])
    exact hik (σ.injective (by rw [h i hik, hi]))
  · exact h k hk

theorem sign_sq (σ : Perm (Fin N)) : ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> rw [h] <;> norm_num

/-- For states that have nothing in common. -/
theorem whole_orth {χ : Fin N → X → ℂ} (h : ∀ i k, i ≠ k → common (χ i) (χ k) = 0) : ((whole (slater χ) : ℝ) : ℂ) = (N.factorial : ℂ) * ∏ i, common (χ i) (χ i) := by
  rw [whole_eq, slater_table, overlap]
  have e : ∀ σ : Perm (Fin N), ∑ τ : Perm (Fin N), ((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * ∏ j, common (χ (σ j)) (χ (τ j)) = ∏ i, common (χ i) (χ i) := fun σ => by
    rw [Finset.sum_eq_single σ]
    · rw [sign_sq, one_mul]; exact Equiv.prod_comp σ fun i => common (χ i) (χ i)
    · intro τ _ hne
      obtain ⟨j, hj⟩ : ∃ j, σ j ≠ τ j := by
        by_contra hc; push Not at hc; exact hne (Equiv.ext fun k => (hc k).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (h _ _ hj), mul_zero]
    · intro hn; exact absurd (Finset.mem_univ σ) hn
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- What `T` does to the electron at the place `j`. -/
def atPlace (j : Fin N) (T : Matrix X X ℂ) (Ψ : (Fin N → X) → ℂ) (x : Fin N → X) : ℂ := ∑ b, T (x j) b * Ψ (Function.update x j b)

/-- What `T` does to every electron. -/
def everywhere (T : Matrix X X ℂ) (Ψ : (Fin N → X) → ℂ) (x : Fin N → X) : ℂ := ∑ y : Fin N → X, (∏ j, T (x j) (y j)) * Ψ y

theorem atPlace_slater (j : Fin N) (T : Matrix X X ℂ) (ψ : Fin N → X → ℂ) : atPlace j T (slater ψ) = table fun k i => if k = j then T *ᵥ ψ i else ψ i := by
  funext x
  rw [atPlace, table]
  have row : ∀ χ : Fin N → Fin N → ℂ, (of fun i k => χ k i).det = detRowAlternating χ := fun χ => by rw [← det_transpose]; rfl
  have e1 : ∀ b, slater ψ (Function.update x j b) = detRowAlternating (Function.update (fun k i => ψ i (x k)) j fun i => ψ i b) := fun b => by
    rw [slater, row fun k i => ψ i (Function.update x j b k)]
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have e2 : (of fun i k => (if k = j then T *ᵥ ψ i else ψ i) (x k)).det = detRowAlternating (Function.update (fun k i => ψ i (x k)) j (∑ b, T (x j) b • fun i => ψ i b)) := by
    rw [row fun k i => (if k = j then T *ᵥ ψ i else ψ i) (x k)]
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk
      funext i
      simp [mulVec, dotProduct, Finset.sum_apply]
    · simp [hk]
  rw [e2, AlternatingMap.map_update_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [e1, AlternatingMap.map_update_smul, smul_eq_mul]

theorem everywhere_slater (T : Matrix X X ℂ) (ψ : Fin N → X → ℂ) : everywhere T (slater ψ) = slater fun i => T *ᵥ ψ i := by
  funext x
  rw [everywhere, slater, det_apply']
  simp only [slater, det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : ∀ y : Fin N → X, (∏ j, T (x j) (y j)) * (((Perm.sign σ : ℤ) : ℂ) * ∏ i, of (fun i j => ψ i (y j)) (σ i) i) = ((Perm.sign σ : ℤ) : ℂ) * ∏ j, T (x j) (y j) * ψ (σ j) (y j) := fun y => by
    rw [Finset.prod_mul_distrib]; simp only [of_apply]; ring
  simp only [e]
  rw [← Finset.mul_sum]
  congr 1
  simp only [of_apply, mulVec, dotProduct]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **The mean number of electrons in the levels of `P`.** -/
def above (P : Matrix X X ℂ) (Ψ : (Fin N → X) → ℂ) : ℝ := (∑ j, whole (atPlace j P Ψ)) / whole Ψ

/-- **The chance that none of them is there.** -/
def noneAbove (P : Matrix X X ℂ) (Ψ : (Fin N → X) → ℂ) : ℝ := whole (everywhere (1 - P) Ψ) / whole Ψ

theorem common_self (v : X → ℂ) : common v v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
  rw [common]; push_cast
  exact Finset.sum_congr rfl fun x _ => by rw [star_def, conj_mul']

theorem whole_one {ψ : Fin N → X → ℂ} (h : ∀ i k, common (ψ i) (ψ k) = if i = k then 1 else 0) : whole (slater ψ) = N.factorial := by
  have h1 := whole_orth (χ := ψ) fun i k hik => by rw [h, if_neg hik]
  simp only [h, if_true, Finset.prod_const_one, mul_one] at h1
  exact_mod_cast h1

/-- **For electrons in given states the mean is the sum of their chances.** -/
theorem above_slater (P : Matrix X X ℂ) {ψ : Fin N → X → ℂ} (h : ∀ i k, common (ψ i) (ψ k) = if i = k then 1 else 0) : above P (slater ψ) = ∑ i, ∑ x, ‖(P *ᵥ ψ i) x‖ ^ 2 := by
  have f0 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have one : ∀ j, ((whole (atPlace j P (slater ψ)) : ℝ) : ℂ) = ∑ σ : Perm (Fin N), common (P *ᵥ ψ (σ j)) (P *ᵥ ψ (σ j)) := fun j => by
    rw [whole_eq, atPlace_slater, overlap]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single σ]
    · rw [sign_sq, one_mul, Finset.prod_eq_single j]
      · rw [if_pos rfl]
      · intro k _ hk; rw [if_neg hk, h, if_pos rfl]
      · intro hn; exact absurd (Finset.mem_univ j) hn
    · intro τ _ hne
      obtain ⟨k, hk, hkj⟩ : ∃ k, σ k ≠ τ k ∧ k ≠ j := by
        by_contra hc; push Not at hc
        exact hne (perm_eq j fun k hk => by by_contra h'; exact hk (hc k (fun h2 => h' h2.symm)))
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp only [if_neg hkj, h, if_neg hk]), mul_zero]
    · intro hn; exact absurd (Finset.mem_univ σ) hn
  have tot : ((∑ j, whole (atPlace j P (slater ψ)) : ℝ) : ℂ) = ((N.factorial * ∑ i, ∑ x, ‖(P *ᵥ ψ i) x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [one]
    rw [Finset.sum_comm]
    have e : ∀ σ : Perm (Fin N), ∑ j, common (P *ᵥ ψ (σ j)) (P *ᵥ ψ (σ j)) = ∑ i, common (P *ᵥ ψ i) (P *ᵥ ψ i) := fun σ => Equiv.sum_comp σ fun i => common (P *ᵥ ψ i) (P *ᵥ ψ i)
    simp only [e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp only [common_self]
    push_cast; rfl
  rw [above, whole_one h, ofReal_injective tot, mul_div_cancel_left₀ _ f0.ne']

/-- **And the chance of none is the product of what they miss**, if what is left of them has nothing in common. -/
theorem none_slater (P : Matrix X X ℂ) {ψ : Fin N → X → ℂ} (h : ∀ i k, common (ψ i) (ψ k) = if i = k then 1 else 0) (h' : ∀ i k, i ≠ k → common ((1 - P) *ᵥ ψ i) ((1 - P) *ᵥ ψ k) = 0) :
    noneAbove P (slater ψ) = ∏ i, ∑ x, ‖((1 - P) *ᵥ ψ i) x‖ ^ 2 := by
  have f0 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h1 := whole_orth h'
  simp only [common_self] at h1
  have h2 : whole (slater fun i => (1 - P) *ᵥ ψ i) = N.factorial * ∏ i, ∑ x, ‖((1 - P) *ᵥ ψ i) x‖ ^ 2 := by exact_mod_cast h1
  rw [noneAbove, everywhere_slater, whole_one h, h2, mul_div_cancel_left₀ _ f0.ne']

end many

/-! ## 3. Dirac's waves that start below -/

section dirac
variable {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℂ} {μ p ε : ℝ}

/-- The two parts of the one wave of `OneWave.lean` that starts below, with the whole one. -/
def partA (κ x : ℝ) : ℂ := (((√(‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2))⁻¹ : ℝ) : ℂ) * topF κ (-x)

def partB (κ x : ℝ) : ℂ := (((√(‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2))⁻¹ : ℝ) : ℂ) * -lowF κ (-x)

theorem part_pos {κ : ℝ} (hκ : 0 < κ) : 0 < ‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2 := by
  obtain ⟨m1, m2⟩ := middle hκ
  have s0 := Real.sinh_pos_iff.2 (show 0 < Real.pi * (κ ^ 2 / 4) by positivity)
  have c0 := Real.cosh_pos (Real.pi * (κ ^ 2 / 4))
  rw [m1, m2]; positivity

theorem part_wave {κ : ℝ} (hκ : 0 < κ) : Wave κ (partA κ) (partB κ) := by
  have h := (special hκ.ne').reverse
  constructor
  · intro x; refine ((h.top x).const_mul _).congr_deriv ?_; rw [partA, partB]; ring
  · intro x; refine ((h.low x).const_mul _).congr_deriv ?_; rw [partA, partB]; ring

theorem part_whole {κ : ℝ} (hκ : 0 < κ) (x : ℝ) : ‖partA κ x‖ ^ 2 + ‖partB κ x‖ ^ 2 = 1 := by
  have h0 := part_pos hκ
  rw [share_kept (part_wave hκ) x 0, partA, partB, norm_mul, norm_mul, norm_neg, neg_zero, mul_pow, mul_pow, ← mul_add, norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']

/-- **Its chances at the end.** -/
theorem part_end {κ : ℝ} (hκ : 0 < κ) : Tendsto (fun x => ‖partA κ x‖ ^ 2) atTop (𝓝 (Real.exp (-(Real.pi * κ ^ 2)))) ∧ Tendsto (fun x => ‖partB κ x‖ ^ 2) atTop (𝓝 (1 - Real.exp (-(Real.pi * κ ^ 2)))) ∧ Tendsto (partB κ) atBot (𝓝 0) := by
  have hb : Tendsto (partB κ) atBot (𝓝 0) := by
    have h1 := (((low_small κ).comp tendsto_neg_atBot_atTop).neg).const_mul (((√(‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2))⁻¹ : ℝ) : ℂ)
    rwa [neg_zero, mul_zero] at h1
  obtain ⟨c1, c2⟩ := chance hκ (part_wave hκ) hb
  rw [part_whole hκ 0, one_mul] at c1 c2
  exact ⟨c1, c2, hb⟩

/-- **An electron that starts below**: `v` is the direction of the lower level long before, and `M v/μ` what the gap turns it into. -/
def seaWave (M : Matrix (Fin n) (Fin n) ℂ) (μ p ε : ℝ) (v : Fin n → ℂ) (t : ℝ) : Fin n → ℂ := partA (μ / √ε) (√ε * (t + p / ε)) • v + partB (μ / √ε) (√ε * (t + p / ε)) • ((μ : ℂ)⁻¹ • (M *ᵥ v))

theorem turned (S : Split A M μ) (hμ : 0 < μ) {v : Fin n → ℂ} (hv : A *ᵥ v = v) : A *ᵥ ((μ : ℂ)⁻¹ • (M *ᵥ v)) = -((μ : ℂ)⁻¹ • (M *ᵥ v)) ∧ M *ᵥ ((μ : ℂ)⁻¹ • (M *ᵥ v)) = (μ : ℂ) • v := by
  have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  constructor
  · rw [mulVec_smul, mulVec_mulVec, S.anti, neg_mulVec, ← mulVec_mulVec, hv, smul_neg]
  · rw [mulVec_smul, mulVec_mulVec, S.sq, smul_mulVec, one_mulVec, smul_smul]
    congr 1; push_cast; field_simp

/-- It goes by Dirac's equation. -/
theorem sea_law (S : Split A M μ) (hμ : 0 < μ) (hε : 0 < ε) {v : Fin n → ℂ} (hv : A *ᵥ v = v) : Law A M p ε (seaWave M μ p ε v) := by
  have s0 : 0 < √ε := Real.sqrt_pos.2 hε
  have W := part_wave (div_pos hμ s0)
  obtain ⟨t1, t2⟩ := turned S hμ hv
  intro t j
  have hx : HasDerivAt (fun t : ℝ => √ε * (t + p / ε)) √ε t := by simpa using ((hasDerivAt_id t).add_const (p / ε)).const_mul √ε
  have d1 := ((W.top _).scomp t hx).mul_const (v j)
  have d2 := ((W.low _).scomp t hx).mul_const (((μ : ℂ)⁻¹ • (M *ᵥ v)) j)
  refine (d1.add d2).congr_deriv ?_
  have hm : M *ᵥ v = (μ : ℂ) • ((μ : ℂ)⁻¹ • (M *ᵥ v)) := by rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.2 hμ.ne'), one_smul]
  have e1 : H A M (p + ε * t) *ᵥ seaWave M μ p ε v t = (((p + ε * t : ℝ) : ℂ) * partA (μ / √ε) (√ε * (t + p / ε)) + μ * partB (μ / √ε) (√ε * (t + p / ε))) • v + (μ * partA (μ / √ε) (√ε * (t + p / ε)) - ((p + ε * t : ℝ) : ℂ) * partB (μ / √ε) (√ε * (t + p / ε))) • ((μ : ℂ)⁻¹ • (M *ᵥ v)) := by
    rw [seaWave, H]
    generalize (μ : ℂ)⁻¹ • (M *ᵥ v) = w at t1 t2 hm ⊢
    rw [add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, hv, t1, t2, hm]
    module
  have x1 : ((√ε : ℝ) : ℂ) * ((√ε * (t + p / ε) : ℝ) : ℂ) = ((p + ε * t : ℝ) : ℂ) := by
    rw [← ofReal_mul]; congr 1
    rw [← mul_assoc, Real.mul_self_sqrt hε.le]; field_simp; ring
  have x2 : ((√ε : ℝ) : ℂ) * ((μ / √ε : ℝ) : ℂ) = μ := by rw [← ofReal_mul]; congr 1; field_simp
  rw [e1, real_smul, real_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-I * partA (μ / √ε) (√ε * (t + p / ε)) * v j + I * partB (μ / √ε) (√ε * (t + p / ε)) * ((μ : ℂ)⁻¹ * (M *ᵥ v) j)) * x1 + (-I * partB (μ / √ε) (√ε * (t + p / ε)) * v j - I * partA (μ / √ε) (√ε * (t + p / ε)) * ((μ : ℂ)⁻¹ * (M *ᵥ v) j)) * x2

/-- Its upper and lower parts. -/
theorem sea_parts (S : Split A M μ) (hμ : 0 < μ) {v : Fin n → ℂ} (hv : A *ᵥ v = v) (t : ℝ) :
    up A (seaWave M μ p ε v t) = partA (μ / √ε) (√ε * (t + p / ε)) • v ∧ dn A (seaWave M μ p ε v t) = partB (μ / √ε) (√ε * (t + p / ε)) • ((μ : ℂ)⁻¹ • (M *ᵥ v)) := by
  obtain ⟨t1, -⟩ := turned S hμ hv
  have e : A *ᵥ seaWave M μ p ε v t = partA (μ / √ε) (√ε * (t + p / ε)) • v - partB (μ / √ε) (√ε * (t + p / ε)) • ((μ : ℂ)⁻¹ • (M *ᵥ v)) := by
    rw [seaWave, mulVec_add, mulVec_smul, mulVec_smul, hv, t1, smul_neg, sub_eq_add_neg]
  constructor
  · rw [up, e, seaWave]; funext j; simp; ring
  · rw [dn, e, seaWave]; funext j; simp; ring

end dirac

/-! ## 4. The sea in the field -/

section sea
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- A state at one momentum, among all. -/
def put (k : K) (v : Fin 4 → ℂ) (x : K × Fin 4) : ℂ := if x.1 = k then v x.2 else 0

/-- The upper levels at every momentum: `(1 + α₃)/2`. -/
def upper : Matrix (K × Fin 4) (K × Fin 4) ℂ := fun x y => if x.1 = y.1 then ((1 / 2 : ℂ) • (1 + alp 2)) x.2 y.2 else 0

theorem upper_put (k : K) (v : Fin 4 → ℂ) : upper *ᵥ put k v = put k (up (alp 2) v) ∧ (1 - upper) *ᵥ put k v = put k (dn (alp 2) v) := by
  have h1 : upper *ᵥ put k v = put k (up (alp 2) v) := by
    funext x
    show ∑ y, upper x y * put k v y = _
    rw [Fintype.sum_prod_type]
    simp only [upper, put]
    rw [Finset.sum_eq_single x.1 (fun l _ hl => by simp [hl.symm]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hk : x.1 = k
    · simp only [hk, if_true]
      have : up (alp 2) v = ((1 / 2 : ℂ) • (1 + alp 2)) *ᵥ v := by rw [up, smul_mulVec, add_mulVec, one_mulVec]
      rw [this]; rfl
    · simp [hk]
  refine ⟨h1, ?_⟩
  rw [sub_mulVec, one_mulVec, h1]
  funext x
  have h2 := congrFun (up_add_dn (A := alp 2) v) x.2
  simp only [Pi.sub_apply, put]
  split_ifs
  · rw [← h2]; simp
  · simp

theorem common_put (k k' : K) (v w : Fin 4 → ℂ) : common (put k v) (put k' w) = if k = k' then common v w else 0 := by
  rw [common, Fintype.sum_prod_type]
  by_cases h : k = k'
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single k (fun l _ hl => by simp [put, hl]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [put, common]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : l = k
    · have : l ≠ k' := fun h2 => h (h1.symm.trans h2)
      simp [put, this]
    · simp [put, h1]

theorem weight_put (k : K) (v : Fin 4 → ℂ) : ∑ x, ‖put k v x‖ ^ 2 = weight v := by
  have h := common_put k k v v
  rw [if_pos rfl, common_self, common_self] at h
  exact ofReal_injective h

/-- The two directions of the lower level long before: the electron's two turns. -/
def two : Fin 2 → Fin 4 → ℂ := ![![(((√2)⁻¹ : ℝ) : ℂ), 0, (((√2)⁻¹ : ℝ) : ℂ), 0], ![0, (((√2)⁻¹ : ℝ) : ℂ), 0, -(((√2)⁻¹ : ℝ) : ℂ)]]

theorem half_sum : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt two_pos.le]; push_cast; norm_num

theorem two_fix (s : Fin 2) : alp 2 *ᵥ two s = two s := by
  rw [two_turns]; fin_cases s <;> simp [two]

theorem two_orth (s s' : Fin 2) : common (two s) (two s') = if s = s' then 1 else 0 := by
  have h := half_sum
  fin_cases s <;> fin_cases s' <;> simp only [common, two, Fin.sum_univ_four] <;> simp [conj_ofReal, -ofReal_inv] <;> linear_combination 2 * h

theorem common_smul (z w : ℂ) (v v' : Fin 4 → ℂ) : common (z • v) (w • v') = star z * w * common v v' := by
  simp only [common, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, star_mul']
  exact Finset.sum_congr rfl fun x _ => by ring

theorem common_add (u v w z : Fin 4 → ℂ) : common (u + v) (w + z) = common u w + common u z + common v w + common v z := by
  simp only [common, ← Finset.sum_add_distrib, Pi.add_apply, star_add]
  exact Finset.sum_congr rfl fun x _ => by ring

variable (m ε : ℝ) (q : K → Fin 3 → ℝ)

/-- Half the gap at a momentum. -/
def gapOf (k : K) : ℝ := √(m ^ 2 + q k 0 ^ 2 + q k 1 ^ 2)

/-- The sea's waves: two for each momentum. -/
def inSea (t : ℝ) (i : K × Fin 2) : K × Fin 4 → ℂ := put i.1 (seaWave (across alp bet m (q i.1)) (gapOf m q i.1) (q i.1 2) ε (two i.2) t)

/-- **The full sea at the time `t`**, as one wave of all its electrons. -/
def sea (t : ℝ) : (Fin (Fintype.card (K × Fin 2)) → K × Fin 4) → ℂ := slater fun i => inSea m ε q t ((Fintype.equivFin (K × Fin 2)).symm i)

variable {m ε}

theorem gap_pos (hm : 0 < m) (k : K) : 0 < gapOf m q k := Real.sqrt_pos.2 (by positivity)

/-- The turned directions have nothing in common either. -/
theorem turned_orth (hm : 0 < m) (k : K) (s s' : Fin 2) : common ((gapOf m q k : ℂ)⁻¹ • (across alp bet m (q k) *ᵥ two s)) ((gapOf m q k : ℂ)⁻¹ • (across alp bet m (q k) *ᵥ two s')) = if s = s' then 1 else 0 := by
  have S : Split (alp 2) (across alp bet m (q k)) (gapOf m q k) := dirac_split dirac_matrices (q k) m
  have g0 := gap_pos q hm k
  have gc : (gapOf m q k : ℂ) ≠ 0 := ofReal_ne_zero.2 g0.ne'
  have h1 : common (across alp bet m (q k) *ᵥ two s) (across alp bet m (q k) *ᵥ two s') = (gapOf m q k : ℂ) ^ 2 * common (two s) (two s') := by
    have e : ∀ v w : Fin 4 → ℂ, common v w = star v ⬝ᵥ w := fun v w => rfl
    rw [e, e, star_mulVec, S.hermM.eq, ← dotProduct_mulVec, mulVec_mulVec, S.sq, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast; rfl
  rw [common_smul, h1, two_orth, star_inv₀, star_def, conj_ofReal]
  split_ifs
  · field_simp
  · simp

/-- **They have nothing in common**, at every time. -/
theorem sea_orth (hm : 0 < m) (hε : 0 < ε) (t : ℝ) (i k : K × Fin 2) : common (inSea m ε q t i) (inSea m ε q t k) = if i = k then 1 else 0 := by
  obtain ⟨i, s⟩ := i
  obtain ⟨k, s'⟩ := k
  rw [inSea, inSea, common_put]
  by_cases h : i = k
  · subst h
    have S : Split (alp 2) (across alp bet m (q i)) (gapOf m q i) := dirac_split dirac_matrices (q i) m
    have g0 := gap_pos q hm i
    have κ0 : 0 < gapOf m q i / √ε := div_pos g0 (Real.sqrt_pos.2 hε)
    have hw := part_whole κ0 (√ε * (t + q i 2 / ε))
    -- what is above has nothing in common with what is below
    have cross : ∀ s s' : Fin 2, common (two s) ((gapOf m q i : ℂ)⁻¹ • (across alp bet m (q i) *ᵥ two s')) = 0 ∧ common ((gapOf m q i : ℂ)⁻¹ • (across alp bet m (q i) *ᵥ two s')) (two s) = 0 := fun s s' => by
      obtain ⟨t1, -⟩ := turned S g0 (two_fix s')
      have e : ∀ v w : Fin 4 → ℂ, common v w = star v ⬝ᵥ w := fun v w => rfl
      have h1 : ∀ v w : Fin 4 → ℂ, star v ⬝ᵥ (alp 2 *ᵥ w) = star (alp 2 *ᵥ v) ⬝ᵥ w := fun v w => by rw [star_mulVec, S.hermA.eq, dotProduct_mulVec]
      constructor
      · have h2 := h1 (two s) ((gapOf m q i : ℂ)⁻¹ • (across alp bet m (q i) *ᵥ two s'))
        rw [t1, two_fix, dotProduct_neg] at h2
        rw [e]; exact self_eq_neg.1 h2.symm
      · have h2 := h1 ((gapOf m q i : ℂ)⁻¹ • (across alp bet m (q i) *ᵥ two s')) (two s)
        rw [t1, two_fix, star_neg, neg_dotProduct] at h2
        rw [e]; exact self_eq_neg.1 h2
    rw [if_pos rfl, seaWave, seaWave, common_add, common_smul, common_smul, common_smul, common_smul, two_orth, turned_orth q hm, (cross s s').1, (cross s' s).2, mul_zero, mul_zero, add_zero, add_zero, star_def, conj_mul', conj_mul']
    by_cases hs : s = s'
    · subst hs
      rw [if_pos rfl, if_pos rfl, mul_one, mul_one]
      exact_mod_cast congrArg Complex.ofReal hw
    · rw [if_neg hs, if_neg (fun h => hs (Prod.mk.inj h).2), mul_zero, mul_zero, add_zero]
  · rw [if_neg h, if_neg (fun h' => h (Prod.mk.inj h').1)]

/-- Each starts wholly below, and goes by Dirac's equation. -/
theorem sea_starts_below (hm : 0 < m) (hε : 0 < ε) (k : K) (s : Fin 2) :
    Dirac alp bet m ε (plane (q k) (seaWave (across alp bet m (q k)) (gapOf m q k) (q k 2) ε (two s))) ∧ Tendsto (fun t => weight (dn (alp 2) (seaWave (across alp bet m (q k)) (gapOf m q k) (q k 2) ε (two s) t))) atBot (𝓝 0) := by
  have S : Split (alp 2) (across alp bet m (q k)) (gapOf m q k) := dirac_split dirac_matrices (q k) m
  have g0 := gap_pos q hm k
  have s0 := Real.sqrt_pos.2 hε
  refine ⟨(dirac_plane _ _).2 (sea_law S g0 hε (two_fix s)), ?_⟩
  have h1 : Tendsto (fun t : ℝ => √ε * (t + q k 2 / ε)) atBot atBot := (tendsto_atBot_add_const_right _ _ tendsto_id).const_mul_atBot s0
  have h2 := ((part_end (div_pos g0 s0)).2.2.comp h1).norm.pow 2
  rw [norm_zero, zero_pow two_ne_zero] at h2
  refine h2.congr fun t => ?_
  have h3 := turned_orth q hm k s s
  have h4 : common (dn (alp 2) (seaWave (across alp bet m (q k)) (gapOf m q k) (q k 2) ε (two s) t)) (dn (alp 2) (seaWave (across alp bet m (q k)) (gapOf m q k) (q k 2) ε (two s) t)) = ((‖partB (gapOf m q k / √ε) (√ε * (t + q k 2 / ε))‖ ^ 2 : ℝ) : ℂ) := by
    rw [(sea_parts S g0 (two_fix s) t).2, common_smul, h3, if_pos rfl, mul_one, star_def, conj_mul']; push_cast; rfl
  rw [common_self] at h4
  exact (ofReal_injective h4).symm

/-- What each has above and below at the time `t`. -/
theorem sea_sizes (hm : 0 < m) (t : ℝ) (i : K × Fin 2) :
    ∑ x, ‖(upper *ᵥ inSea m ε q t i) x‖ ^ 2 = ‖partA (gapOf m q i.1 / √ε) (√ε * (t + q i.1 2 / ε))‖ ^ 2 ∧ ∑ x, ‖((1 - upper) *ᵥ inSea m ε q t i) x‖ ^ 2 = ‖partB (gapOf m q i.1 / √ε) (√ε * (t + q i.1 2 / ε))‖ ^ 2 := by
  have S : Split (alp 2) (across alp bet m (q i.1)) (gapOf m q i.1) := dirac_split dirac_matrices (q i.1) m
  have g0 := gap_pos q hm i.1
  obtain ⟨p1, p2⟩ := sea_parts (p := q i.1 2) (ε := ε) S g0 (two_fix i.2) t
  have w : ∀ (z : ℂ) (v : Fin 4 → ℂ), common v v = 1 → weight (z • v) = ‖z‖ ^ 2 := fun z v hv => by
    have h := common_smul z z v v
    rw [hv, mul_one, common_self, star_def, conj_mul'] at h
    refine ofReal_injective ?_
    show ((∑ x, ‖(z • v) x‖ ^ 2 : ℝ) : ℂ) = _
    rw [h]; push_cast; rfl
  constructor
  · rw [inSea, (upper_put _ _).1, weight_put, p1]
    exact w _ _ (by rw [two_orth, if_pos rfl])
  · rw [inSea, (upper_put _ _).2, weight_put, p2]
    exact w _ _ (by rw [turned_orth q hm, if_pos rfl])

theorem later (hε : 0 < ε) (k : K) : Tendsto (fun t : ℝ => √ε * (t + q k 2 / ε)) atTop atTop := (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop (Real.sqrt_pos.2 hε)

theorem gap_share (hε : 0 < ε) (k : K) : Real.exp (-(Real.pi * (gapOf m q k / √ε) ^ 2)) = HowOften.share m ε (q k 0) (q k 1) := by
  rw [HowOften.share, div_pow, Real.sq_sqrt hε.le, gapOf, Real.sq_sqrt (by positivity)]

/-- The mean number above at the time `t`. -/
theorem sea_above (hm : 0 < m) (hε : 0 < ε) (t : ℝ) : above upper (sea m ε q t) = ∑ k, 2 * ‖partA (gapOf m q k / √ε) (√ε * (t + q k 2 / ε))‖ ^ 2 := by
  rw [sea, above_slater upper fun i k => by rw [sea_orth q hm hε]; simp only [EmbeddingLike.apply_eq_iff_eq]]
  rw [Equiv.sum_comp (Fintype.equivFin (K × Fin 2)).symm fun i => ∑ x, ‖(upper *ᵥ inSea m ε q t i) x‖ ^ 2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two, (sea_sizes q hm t (k, 0)).1, (sea_sizes q hm t (k, 1)).1]; ring

/-- **How many electrons the field lifts out of the full sea**: for each momentum twice the chance of one wave. -/
theorem lifted (hm : 0 < m) (hε : 0 < ε) : Tendsto (fun t => above upper (sea m ε q t)) atTop (𝓝 (∑ k, 2 * HowOften.share m ε (q k 0) (q k 1))) := by
  simp only [sea_above q hm hε]
  refine tendsto_finset_sum _ fun k _ => Tendsto.const_mul 2 ?_
  rw [← gap_share q hε]
  exact (part_end (div_pos (gap_pos q hm k) (Real.sqrt_pos.2 hε))).1.comp (later q hε k)

/-- **As many places are empty below**: at every time the electrons above and below are as many as the sea had. -/
theorem places_left (hm : 0 < m) (hε : 0 < ε) (t : ℝ) : above (1 - upper) (sea m ε q t) = 2 * Fintype.card K - above upper (sea m ε q t) := by
  rw [sea_above q hm hε, sea, above_slater (1 - upper) fun i k => by rw [sea_orth q hm hε]; simp only [EmbeddingLike.apply_eq_iff_eq]]
  rw [Equiv.sum_comp (Fintype.equivFin (K × Fin 2)).symm fun i => ∑ x, ‖((1 - upper) *ᵥ inSea m ε q t i) x‖ ^ 2, Fintype.sum_prod_type, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  have e : ∀ k : K, ∑ s : Fin 2, ∑ x, ‖((1 - upper) *ᵥ inSea m ε q t (k, s)) x‖ ^ 2 + 2 * ‖partA (gapOf m q k / √ε) (√ε * (t + q k 2 / ε))‖ ^ 2 = 2 := fun k => by
    have h := part_whole (div_pos (gap_pos q hm k) (Real.sqrt_pos.2 hε)) (√ε * (t + q k 2 / ε))
    rw [Fin.sum_univ_two, (sea_sizes q hm t (k, 0)).2, (sea_sizes q hm t (k, 1)).2]; linarith
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **The chance that none is lifted** is a product over the momenta: the waves are for themselves. -/
theorem none_lifted (hm : 0 < m) (hε : 0 < ε) : Tendsto (fun t => noneAbove upper (sea m ε q t)) atTop (𝓝 (∏ k, (1 - HowOften.share m ε (q k 0) (q k 1)) ^ 2)) := by
  have g := gap_pos q hm
  have eq : ∀ t, noneAbove upper (sea m ε q t) = ∏ k, (‖partB (gapOf m q k / √ε) (√ε * (t + q k 2 / ε))‖ ^ 2) ^ 2 := fun t => by
    rw [sea, none_slater upper (fun i k => by rw [sea_orth q hm hε]; simp only [EmbeddingLike.apply_eq_iff_eq]) ?_]
    · rw [Equiv.prod_comp (Fintype.equivFin (K × Fin 2)).symm fun i => ∑ x, ‖((1 - upper) *ᵥ inSea m ε q t i) x‖ ^ 2, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fin.prod_univ_two, (sea_sizes q hm t (k, 0)).2, (sea_sizes q hm t (k, 1)).2, sq (_ ^ 2)]
    · intro i k hik
      have hne : (Fintype.equivFin (K × Fin 2)).symm i ≠ (Fintype.equivFin (K × Fin 2)).symm k := fun h => hik ((Fintype.equivFin (K × Fin 2)).symm.injective h)
      generalize (Fintype.equivFin (K × Fin 2)).symm i = i at hne ⊢
      generalize (Fintype.equivFin (K × Fin 2)).symm k = k at hne ⊢
      obtain ⟨i, s⟩ := i
      obtain ⟨k, s'⟩ := k
      rw [inSea, inSea, (upper_put _ _).2, (upper_put _ _).2, common_put]
      by_cases h : i = k
      · subst h
        have hs : s ≠ s' := fun h => hne (by rw [h])
        have S : Split (alp 2) (across alp bet m (q i)) (gapOf m q i) := dirac_split dirac_matrices (q i) m
        rw [if_pos rfl, (sea_parts S (g i) (two_fix s) t).2, (sea_parts S (g i) (two_fix s') t).2, common_smul, turned_orth q hm, if_neg hs, mul_zero]
      · rw [if_neg h]
  simp only [eq]
  refine tendsto_finset_prod _ fun k _ => Tendsto.pow ?_ 2
  rw [← gap_share q hε]
  exact (part_end (div_pos (g k) (Real.sqrt_pos.2 hε))).2.1.comp (later q hε k)

end sea

end RH.ShrinkingPair.FullSea

end

#print axioms RH.ShrinkingPair.FullSea.one_sea
#print axioms RH.ShrinkingPair.FullSea.overlap
#print axioms RH.ShrinkingPair.FullSea.above_slater
#print axioms RH.ShrinkingPair.FullSea.none_slater
#print axioms RH.ShrinkingPair.FullSea.sea_orth
#print axioms RH.ShrinkingPair.FullSea.sea_starts_below
#print axioms RH.ShrinkingPair.FullSea.lifted
#print axioms RH.ShrinkingPair.FullSea.places_left
#print axioms RH.ShrinkingPair.FullSea.none_lifted
