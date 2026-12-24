import Mathlib

/-!
# Two inequalities for ferromagnetic signs, with one side of the system cut out

`V` is a finite set, `A` a part of it, `K x y = K y x ≥ 0` couplings of signs `σ x = ±1`; `cutA A K` keeps the couplings inside
`A`. With `Zs K F = ∑ σ, F σ · exp (½ ∑_{x ≠ y} K x y σ x σ y)`:

* `sign_mono`: `⟨σ c σ y⟩` for the couplings inside `A` alone is at most `⟨σ c σ y⟩` for all couplings;
* `sign_lieb`: for `x ∉ A`, `y ∈ A`, `⟨σ x σ y⟩ ≤ ∑_{b ∉ A, c ∈ A} K b c ⟨σ x σ b⟩ ⟨σ c σ y⟩_A`, the last factor for the couplings
  inside `A` alone.

Both come from one expansion. In a second copy `σ' = σ τ` with the couplings of `A`, the weight of the two copies on a pair of `A` is
`exp (κ s (1 + t)) = 1 + ½ (1 + t) (exp (2 κ s) - 1)`, with `s = σ σ`, `t = τ τ`; expanding over sets of pairs makes `τ` constant along
the chosen pairs, and leaves in `σ` a combination of products of signs with coefficients `≥ 0` (`Pos`).

Why it is here: given the sizes of the first components, the signs of the first components of rotors are such a system. The second
factor of `sign_lieb` depends on `A` alone, so it can be averaged separately from what happens near `x`.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Products of signs -/

/-- A sign as a real number. -/
def sg (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

@[simp] theorem sg_one : sg 1 = 1 := by simp [sg]

@[simp] theorem sg_neg_one : sg (-1) = -1 := by simp [sg]

theorem sg_mul (u v : ℤˣ) : sg (u * v) = sg u * sg v := by simp [sg]

theorem sg_cases (u : ℤˣ) : sg u = 1 ∨ sg u = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem sg_mul_self (u : ℤˣ) : sg u * sg u = 1 := by rcases sg_cases u with h | h <;> rw [h] <;> norm_num

/-- The product of the signs over `S`. -/
def chi (S : Finset V) (σ : V → ℤˣ) : ℝ := ∏ x, if x ∈ S then sg (σ x) else 1

theorem chi_mul (S T : Finset V) (σ : V → ℤˣ) : chi S σ * chi T σ = chi (symmDiff S T) σ := by
  rw [chi, chi, chi, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1, h2, mem_symmDiff, sg_mul_self]

theorem sum_chi_nonneg (S : Finset V) : 0 ≤ ∑ σ : V → ℤˣ, chi S σ := by
  have h := prod_univ_sum (fun _ : V => (univ : Finset ℤˣ)) (fun x u => if x ∈ S then sg u else (1 : ℝ))
  rw [Fintype.piFinset_univ] at h
  unfold chi
  rw [← h]
  refine prod_nonneg fun x _ => ?_
  have hu : (univ : Finset ℤˣ) = {1, -1} := rfl
  rw [hu, sum_pair (by decide)]
  by_cases hx : x ∈ S <;> simp [hx]

/-- The functions of the signs that are combinations of products of signs with coefficients `≥ 0`. -/
def Pos (F : (V → ℤˣ) → ℝ) : Prop := ∃ a : Finset V → ℝ, (∀ S, 0 ≤ a S) ∧ ∀ σ, F σ = ∑ S, a S * chi S σ

theorem Pos.sum_nonneg {F : (V → ℤˣ) → ℝ} (h : Pos F) : 0 ≤ ∑ σ, F σ := by
  obtain ⟨a, ha, hF⟩ := h
  simp only [hF]
  rw [sum_comm]
  refine Finset.sum_nonneg fun S _ => ?_
  rw [← mul_sum]
  exact mul_nonneg (ha S) (sum_chi_nonneg S)

theorem Pos.congr {F G : (V → ℤˣ) → ℝ} (h : Pos F) (e : ∀ σ, G σ = F σ) : Pos G := by
  obtain ⟨a, ha, hF⟩ := h
  exact ⟨a, ha, fun σ => (e σ).trans (hF σ)⟩

theorem pos_const {c : ℝ} (hc : 0 ≤ c) : Pos fun _ : V → ℤˣ => c := by
  refine ⟨fun S => if S = ∅ then c else 0, fun S => by dsimp only; split_ifs <;> simp [hc], fun σ => ?_⟩
  simp [chi]

theorem pos_sg (x : V) : Pos fun σ : V → ℤˣ => sg (σ x) := by
  refine ⟨fun S => if S = {x} then 1 else 0, fun S => by dsimp only; split_ifs <;> norm_num, fun σ => ?_⟩
  simp [chi]

theorem Pos.add {F G : (V → ℤˣ) → ℝ} (hF : Pos F) (hG : Pos G) : Pos fun σ => F σ + G σ := by
  obtain ⟨a, ha, hF⟩ := hF
  obtain ⟨b, hb, hG⟩ := hG
  refine ⟨fun S => a S + b S, fun S => add_nonneg (ha S) (hb S), fun σ => ?_⟩
  dsimp only
  rw [hF, hG, ← sum_add_distrib]
  exact sum_congr rfl fun S _ => by ring

theorem Pos.mul {F G : (V → ℤˣ) → ℝ} (hF : Pos F) (hG : Pos G) : Pos fun σ => F σ * G σ := by
  obtain ⟨a, ha, hF⟩ := hF
  obtain ⟨b, hb, hG⟩ := hG
  refine ⟨fun U => ∑ p : Finset V × Finset V with symmDiff p.1 p.2 = U, a p.1 * b p.2,
    fun U => Finset.sum_nonneg fun p _ => mul_nonneg (ha _) (hb _), fun σ => ?_⟩
  dsimp only
  rw [hF, hG, sum_mul_sum, ← sum_product', ← sum_fiberwise (s := univ ×ˢ univ) (g := fun p : Finset V × Finset V => symmDiff p.1 p.2)]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_mul]
  refine sum_congr (by simp) fun p hp => ?_
  have hU : symmDiff p.1 p.2 = U := (mem_filter.1 hp).2
  rw [← hU, ← chi_mul]; ring

theorem pos_sum {ι : Type*} (I : Finset ι) {F : ι → (V → ℤˣ) → ℝ} (h : ∀ i ∈ I, Pos (F i)) : Pos fun σ => ∑ i ∈ I, F i σ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using pos_const (V := V) le_rfl
  | insert i I hi ih =>
    refine ((h i (mem_insert_self i I)).add (ih fun j hj => h j (mem_insert_of_mem hj))).congr fun σ => ?_
    rw [sum_insert hi]

theorem pos_prod {ι : Type*} (I : Finset ι) {F : ι → (V → ℤˣ) → ℝ} (h : ∀ i ∈ I, Pos (F i)) : Pos fun σ => ∏ i ∈ I, F i σ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using pos_const (V := V) zero_le_one
  | insert i I hi ih =>
    refine ((h i (mem_insert_self i I)).mul (ih fun j hj => h j (mem_insert_of_mem hj))).congr fun σ => ?_
    rw [prod_insert hi]

theorem exp_sign (k : ℝ) (u v : ℤˣ) : Real.exp (k * (sg u * sg v)) = Real.cosh k + Real.sinh k * (sg u * sg v) := by
  have h : sg u * sg v = 1 ∨ sg u * sg v = -1 := by rw [← sg_mul]; exact sg_cases _
  rcases h with h | h <;> rw [h]
  · rw [mul_one, mul_one, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

theorem pos_exp {k : ℝ} (hk : 0 ≤ k) (x y : V) : Pos fun σ : V → ℤˣ => Real.exp (k * (sg (σ x) * sg (σ y))) :=
  ((pos_const (Real.cosh_pos k).le).add ((pos_const (Real.sinh_nonneg_iff.2 hk)).mul ((pos_sg x).mul (pos_sg y)))).congr
    fun σ => exp_sign k _ _

theorem pos_exp_sub_one {k : ℝ} (hk : 0 ≤ k) (x y : V) : Pos fun σ : V → ℤˣ => Real.exp (k * (sg (σ x) * sg (σ y))) - 1 :=
  ((pos_const (sub_nonneg.2 (Real.one_le_cosh k))).add ((pos_const (Real.sinh_nonneg_iff.2 hk)).mul ((pos_sg x).mul (pos_sg y)))).congr
    fun σ => by rw [exp_sign]; ring

/-! ## The energy of the signs, and the part of it inside `A` -/

/-- The energy of the pairs of signs. -/
noncomputable def signE (K : V → V → ℝ) (σ : V → ℤˣ) : ℝ := ∑ x, ∑ y, if x = y then 0 else K x y / 2 * (sg (σ x) * sg (σ y))

/-- The couplings inside `A`. -/
def cutA (A : Finset V) (K : V → V → ℝ) : V → V → ℝ := fun x y => if x ∈ A ∧ y ∈ A then K x y else 0

/-- The unnormalised mean of `F`. -/
noncomputable def Zs (K : V → V → ℝ) (F : (V → ℤˣ) → ℝ) : ℝ := ∑ σ, F σ * Real.exp (signE K σ)

theorem pos_exp_signE {K : V → V → ℝ} (hK : ∀ x y, 0 ≤ K x y) : Pos fun σ => Real.exp (signE K σ) := by
  refine (pos_prod univ (F := fun x σ => ∏ y, Real.exp (if x = y then 0 else K x y / 2 * (sg (σ x) * sg (σ y)))) fun x _ =>
    pos_prod univ fun y _ => ?_).congr fun σ => ?_
  · by_cases hxy : x = y
    · simpa [hxy] using pos_const (V := V) zero_le_one
    · simpa [hxy] using pos_exp (div_nonneg (hK x y) two_pos.le) x y
  · simp only [signE, Real.exp_sum]

/-- The pairs coupling a site outside `A` to one inside `A`, over a part `U` of `A`. -/
def crossE (A U : Finset V) (K : V → V → ℝ) (σ : V → ℤˣ) : ℝ := ∑ b ∈ Aᶜ, ∑ c ∈ U, K b c * (sg (σ b) * sg (σ c))

theorem pos_crossE (A U : Finset V) {K : V → V → ℝ} (hK : ∀ x y, 0 ≤ K x y) : Pos (crossE A U K) :=
  pos_sum _ fun b _ => pos_sum _ fun c _ => (pos_const (hK b c)).mul ((pos_sg b).mul (pos_sg c))

theorem signE_split {K : V → V → ℝ} (hKs : ∀ x y, K x y = K y x) (A : Finset V) (σ : V → ℤˣ) :
    signE K σ = signE (cutA A K) σ + signE (cutA Aᶜ K) σ + crossE A A K σ := by
  have e : ∀ x y : V, (if x = y then 0 else K x y / 2 * (sg (σ x) * sg (σ y)))
      = (if x = y then 0 else cutA A K x y / 2 * (sg (σ x) * sg (σ y))) + (if x = y then 0 else cutA Aᶜ K x y / 2 * (sg (σ x) * sg (σ y)))
        + ((if x ∈ Aᶜ then if y ∈ A then K x y / 2 * (sg (σ x) * sg (σ y)) else 0 else 0)
          + (if y ∈ Aᶜ then if x ∈ A then K y x / 2 * (sg (σ y) * sg (σ x)) else 0 else 0)) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; by_cases hx : x ∈ A <;> simp [hx]
    · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, hxy, cutA]
      rw [hKs x y]; ring
  have h1 : ∑ x, ∑ y, (if x ∈ Aᶜ then if y ∈ A then K x y / 2 * (sg (σ x) * sg (σ y)) else 0 else 0) = crossE A A K σ / 2 := by
    rw [crossE, sum_div, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ Aᶜ)]
    rw [sum_eq_zero (s := univ.filter fun x => x ∉ Aᶜ) fun x hx => by
      rw [mem_filter] at hx; simp only [if_neg hx.2, sum_const_zero], add_zero]
    refine sum_congr (by ext; simp) fun x hx => ?_
    have hx' : x ∈ Aᶜ := hx
    simp only [if_pos hx']
    rw [← sum_filter, sum_div]
    exact sum_congr (by ext; simp) fun y _ => by ring
  simp only [signE]
  simp only [e, sum_add_distrib]
  rw [h1, sum_comm (f := fun x y => if y ∈ Aᶜ then if x ∈ A then K y x / 2 * (sg (σ y) * sg (σ x)) else 0 else 0), h1]
  ring

/-! ## The expansion of two copies -/

/-- The sign patterns that are constant along the pairs of `ω`. -/
def Cst (ω : Finset (V × V)) : Finset (V → ℤˣ) := univ.filter fun τ => ∀ p ∈ ω, τ p.1 = τ p.2

/-- The weight in `σ` of a set `ω` of chosen pairs. -/
noncomputable def pairW (K : V → V → ℝ) (ω : Finset (V × V)) (σ : V → ℤˣ) : ℝ :=
  ∏ p ∈ ω, (Real.exp ((if p.1 = p.2 then 0 else K p.1 p.2) * (sg (σ p.1) * sg (σ p.2))) - 1)

theorem pos_pairW {K : V → V → ℝ} (hK : ∀ x y, 0 ≤ K x y) (ω : Finset (V × V)) : Pos (pairW K ω) :=
  pos_prod _ fun p _ => pos_exp_sub_one (by split_ifs; exacts [le_rfl, hK _ _]) _ _

theorem two_copies (K : V → V → ℝ) (σ τ : V → ℤˣ) :
    Real.exp (signE K σ + signE K (σ * τ)) = ∑ ω : Finset (V × V), (if τ ∈ Cst ω then 1 else 0) * pairW K ω σ := by
  have h1 : signE K σ + signE K (σ * τ) = ∑ p : V × V, (if p.1 = p.2 then 0 else K p.1 p.2) / 2 * (sg (σ p.1) * sg (σ p.2)) * (1 + sg (τ p.1) * sg (τ p.2)) := by
    rw [signE, signE, ← sum_add_distrib, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [if_neg hxy, Pi.mul_apply, sg_mul]; ring
  have h2 : ∀ p : V × V, Real.exp ((if p.1 = p.2 then 0 else K p.1 p.2) / 2 * (sg (σ p.1) * sg (σ p.2)) * (1 + sg (τ p.1) * sg (τ p.2)))
      = 1 + (if τ p.1 = τ p.2 then 1 else 0) * (Real.exp ((if p.1 = p.2 then 0 else K p.1 p.2) * (sg (σ p.1) * sg (σ p.2))) - 1) := by
    intro p
    by_cases h : τ p.1 = τ p.2
    · rw [h, sg_mul_self, if_pos rfl]
      rw [show (if p.1 = p.2 then 0 else K p.1 p.2) / 2 * (sg (σ p.1) * sg (σ p.2)) * (1 + 1)
        = (if p.1 = p.2 then 0 else K p.1 p.2) * (sg (σ p.1) * sg (σ p.2)) by ring]
      ring
    · have h3 : sg (τ p.1) * sg (τ p.2) = -1 := by
        rcases Int.units_eq_one_or (τ p.1) with h1 | h1 <;> rcases Int.units_eq_one_or (τ p.2) with h2 | h2 <;>
          simp_all
      rw [h3, if_neg h]; simp
  rw [h1, Real.exp_sum]
  simp only [h2]
  rw [prod_one_add, powerset_univ]
  refine sum_congr rfl fun ω _ => ?_
  rw [prod_mul_distrib, pairW]
  congr 1
  by_cases h : τ ∈ Cst ω
  · rw [if_pos h]
    exact prod_eq_one fun p hp => if_pos ((mem_filter.1 h).2 p hp)
  · rw [if_neg h]
    have : ∃ p ∈ ω, ¬ τ p.1 = τ p.2 := by
      by_contra hc
      push_neg at hc
      exact h (mem_filter.2 ⟨mem_univ _, hc⟩)
    obtain ⟨p, hp, hne⟩ := this
    exact prod_eq_zero hp (if_neg hne)

theorem mul_mem_Cst {ω : Finset (V × V)} {τ τ' : V → ℤˣ} (h : τ ∈ Cst ω) (h' : τ' ∈ Cst ω) : τ' * τ ∈ Cst ω := by
  refine mem_filter.2 ⟨mem_univ _, fun p hp => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, (mem_filter.1 h).2 p hp, (mem_filter.1 h').2 p hp]

/-- The sites tied to `y` by the pairs of `ω`. -/
def tied (ω : Finset (V × V)) (y : V) : Finset V := univ.filter fun c => ∀ τ ∈ Cst ω, τ c = τ y

theorem sum_Cst (ω : Finset (V × V)) (c y : V) :
    ∑ τ ∈ Cst ω, sg (τ c) * sg (τ y) = if c ∈ tied ω y then ((Cst ω).card : ℝ) else 0 := by
  by_cases h : c ∈ tied ω y
  · rw [if_pos h, sum_congr rfl fun τ hτ => show sg (τ c) * sg (τ y) = 1 by rw [(mem_filter.1 h).2 τ hτ, sg_mul_self]]
    simp
  · rw [if_neg h]
    have : ∃ τ' ∈ Cst ω, τ' c ≠ τ' y := by
      by_contra hc
      push_neg at hc
      exact h (mem_filter.2 ⟨mem_univ _, hc⟩)
    obtain ⟨τ', hτ', hne⟩ := this
    have h3 : sg (τ' c) * sg (τ' y) = -1 := by
      rcases Int.units_eq_one_or (τ' c) with h1 | h1 <;> rcases Int.units_eq_one_or (τ' y) with h2 | h2 <;> simp_all
    have h4 : ∑ τ ∈ Cst ω, sg (τ c) * sg (τ y) = ∑ τ ∈ Cst ω, sg ((τ' * τ) c) * sg ((τ' * τ) y) := by
      refine (sum_bij (fun τ _ => τ' * τ) (fun τ hτ => mul_mem_Cst hτ hτ') (fun a _ b _ hab => mul_left_cancel hab) (fun τ hτ => ?_)
        fun τ _ => rfl).symm
      have hinv : τ'⁻¹ ∈ Cst ω := mem_filter.2 ⟨mem_univ _, fun p hp => by
        rw [Pi.inv_apply, Pi.inv_apply, (mem_filter.1 hτ').2 p hp]⟩
      exact ⟨τ'⁻¹ * τ, mul_mem_Cst hτ hinv, by simp⟩
    have h5 : ∑ τ ∈ Cst ω, sg ((τ' * τ) c) * sg ((τ' * τ) y) = -∑ τ ∈ Cst ω, sg (τ c) * sg (τ y) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun τ _ => ?_
      rw [Pi.mul_apply, Pi.mul_apply, sg_mul, sg_mul]
      calc sg (τ' c) * sg (τ c) * (sg (τ' y) * sg (τ y)) = (sg (τ' c) * sg (τ' y)) * (sg (τ c) * sg (τ y)) := by ring
        _ = _ := by rw [h3]; ring
    linarith [h4.trans h5]

/-- **Two copies**: a sum over two sign patterns, the second with the couplings inside `A`, as a sum over sets of pairs. -/
theorem two_copies_sum {K : V → V → ℝ} (hKs : ∀ x y, K x y = K y x) (A : Finset V) (Φ : (V → ℤˣ) → (V → ℤˣ) → ℝ) :
    ∑ σ, ∑ σ', Φ σ σ' * (Real.exp (signE K σ) * Real.exp (signE (cutA A K) σ'))
      = ∑ ω : Finset (V × V), ∑ σ, Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ * ∑ τ ∈ Cst ω, Φ σ (σ * τ) := by
  rw [sum_comm (s := (univ : Finset (Finset (V × V))))]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  simp only [Equiv.coe_mulLeft]
  have h : ∀ τ : V → ℤˣ, Φ σ (σ * τ) * (Real.exp (signE K σ) * Real.exp (signE (cutA A K) (σ * τ)))
      = ∑ ω : Finset (V × V), Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ * (if τ ∈ Cst ω then Φ σ (σ * τ) else 0) := by
    intro τ
    have e : Real.exp (signE K σ) * Real.exp (signE (cutA A K) (σ * τ))
        = Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * Real.exp (signE (cutA A K) σ + signE (cutA A K) (σ * τ)) := by
      rw [← Real.exp_add, ← Real.exp_add, signE_split hKs A σ]; congr 1; ring
    rw [e, two_copies, mul_sum, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hτ : τ ∈ Cst ω
    · simp only [if_pos hτ]; ring
    · simp only [if_neg hτ]; ring
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_ite_mem, univ_inter]

theorem cutA_nonneg (A : Finset V) {K : V → V → ℝ} (hK : ∀ x y, 0 ≤ K x y) (x y : V) : 0 ≤ cutA A K x y := by
  unfold cutA; split_ifs; exacts [hK x y, le_rfl]

/-- **Cutting couplings lowers the correlations of signs.** -/
theorem sign_mono {K : V → V → ℝ} (hKs : ∀ x y, K x y = K y x) (hK : ∀ x y, 0 ≤ K x y) (A : Finset V) (c y : V) :
    Zs (cutA A K) (fun σ => sg (σ c) * sg (σ y)) * Zs K (fun _ => 1) ≤ Zs K (fun σ => sg (σ c) * sg (σ y)) * Zs (cutA A K) fun _ => 1 := by
  have h := two_copies_sum hKs A fun σ σ' => sg (σ c) * sg (σ y) - sg (σ' c) * sg (σ' y)
  have h1 : ∑ σ, ∑ σ', (sg (σ c) * sg (σ y) - sg (σ' c) * sg (σ' y)) * (Real.exp (signE K σ) * Real.exp (signE (cutA A K) σ'))
      = Zs K (fun σ => sg (σ c) * sg (σ y)) * Zs (cutA A K) (fun _ => 1) - Zs (cutA A K) (fun σ => sg (σ c) * sg (σ y)) * Zs K fun _ => 1 := by
    simp only [Zs, sub_mul, sum_sub_distrib, one_mul]
    congr 1
    · rw [sum_mul_sum]; exact sum_congr rfl fun σ _ => sum_congr rfl fun σ' _ => by ring
    · rw [mul_comm, sum_mul_sum]; exact sum_congr rfl fun σ _ => sum_congr rfl fun σ' _ => by ring
  have h2 : 0 ≤ ∑ ω : Finset (V × V), ∑ σ, Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ
      * ∑ τ ∈ Cst ω, (sg (σ c) * sg (σ y) - sg ((σ * τ) c) * sg ((σ * τ) y)) := by
    refine Finset.sum_nonneg fun ω _ => ?_
    have e : ∀ σ : V → ℤˣ, ∑ τ ∈ Cst ω, (sg (σ c) * sg (σ y) - sg ((σ * τ) c) * sg ((σ * τ) y))
        = sg (σ c) * sg (σ y) * ∑ τ ∈ Cst ω, (1 - sg (τ c) * sg (τ y)) := by
      intro σ; rw [mul_sum]; refine sum_congr rfl fun τ _ => ?_
      rw [Pi.mul_apply, Pi.mul_apply, sg_mul, sg_mul]; ring
    have e0 : 0 ≤ ∑ τ ∈ Cst ω, (1 - sg (τ c) * sg (τ y)) := Finset.sum_nonneg fun τ _ => by
      rcases sg_cases (τ c) with h | h <;> rcases sg_cases (τ y) with h' | h' <;> rw [h, h'] <;> norm_num
    simp only [e]
    have hexp : Pos fun σ => Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) := by
      refine ((pos_exp_signE (cutA_nonneg Aᶜ hK)).mul (pos_prod Aᶜ (F := fun b σ => ∏ c ∈ A, Real.exp (K b c * (sg (σ b) * sg (σ c))))
        fun b _ => pos_prod A fun c _ => pos_exp (hK b c) b c)).congr fun σ => ?_
      rw [Real.exp_add, crossE, Real.exp_sum]; simp only [Real.exp_sum]
    exact ((hexp.mul (pos_pairW (cutA_nonneg A hK) ω)).mul (((pos_sg c).mul (pos_sg y)).mul (pos_const e0))).sum_nonneg
  linarith [h, h1, h2]

theorem pos_exp_crossE (A U : Finset V) {K : V → V → ℝ} (hK : ∀ x y, 0 ≤ K x y) {θ : ℝ} (hθ : 0 ≤ θ) :
    Pos fun σ => Real.exp (θ * crossE A U K σ) := by
  refine (pos_prod Aᶜ (F := fun b σ => ∏ c ∈ U, Real.exp (θ * K b c * (sg (σ b) * sg (σ c))))
    fun b _ => pos_prod U fun c _ => pos_exp (mul_nonneg hθ (hK b c)) b c).congr fun σ => ?_
  rw [crossE, mul_sum, Real.exp_sum]
  refine prod_congr rfl fun b _ => ?_
  rw [mul_sum, Real.exp_sum]
  exact prod_congr rfl fun c _ => by congr 1; ring

/-- If `∑ a = 0` and `∑ a w² e^{θ w} ≥ 0` for `θ ≥ 0`, then `∑ a e^w ≤ ∑ a w e^w`. -/
theorem exp_tangent {ι : Type*} (I : Finset ι) (a w : ι → ℝ) (h0 : ∑ i ∈ I, a i = 0)
    (h2 : ∀ θ : ℝ, 0 ≤ θ → 0 ≤ ∑ i ∈ I, a i * w i ^ 2 * Real.exp (θ * w i)) :
    ∑ i ∈ I, a i * Real.exp (w i) ≤ ∑ i ∈ I, a i * w i * Real.exp (w i) := by
  let g : ℝ → ℝ := fun θ => ∑ i ∈ I, a i * ((θ * w i - 1) * Real.exp (θ * w i))
  have hd : ∀ θ, HasDerivAt g (θ * ∑ i ∈ I, a i * w i ^ 2 * Real.exp (θ * w i)) θ := by
    intro θ
    have h1 : ∀ i ∈ I, HasDerivAt (fun θ : ℝ => a i * ((θ * w i - 1) * Real.exp (θ * w i))) (θ * (a i * w i ^ 2 * Real.exp (θ * w i))) θ := by
      intro i _
      have e1 : HasDerivAt (fun θ : ℝ => θ * w i) (w i) θ := by simpa using (hasDerivAt_id θ).mul_const (w i)
      exact (((e1.sub_const 1).mul e1.exp).const_mul (a i)).congr_deriv (by ring)
    rw [mul_sum]
    exact HasDerivAt.fun_sum h1
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun θ _ => (hd θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hd θ).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hd θ).deriv]
    exact mul_nonneg hθ.1.le (h2 θ hθ.1.le)
  have h3 := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  have h4 : g 0 = 0 := by
    simp only [g, zero_mul, zero_sub, Real.exp_zero, mul_one, mul_neg, sum_neg_distrib, h0, neg_zero]
  have h5 : g 1 = ∑ i ∈ I, a i * w i * Real.exp (w i) - ∑ i ∈ I, a i * Real.exp (w i) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [one_mul]; ring
  linarith

/-- For one set `ω` of chosen pairs: only the couplings into the sites tied to `y` join `x` to `y`. -/
theorem tied_bound {K : V → V → ℝ} (hK : ∀ x y, 0 ≤ K x y) (A : Finset V) (ω : Finset (V × V)) {x y : V} (hx : x ∉ A)
    (hy : y ∈ A) :
    ∑ σ : V → ℤˣ, Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ * (sg (σ x) * sg (σ y))
      ≤ ∑ σ : V → ℤˣ, Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ *
        (crossE A (A ∩ tied ω y) K σ * (sg (σ x) * sg (σ y))) := by
  set U := A ∩ tied ω y with hU
  have hyU : y ∈ U := mem_inter.2 ⟨hy, mem_filter.2 ⟨mem_univ _, fun _ _ => rfl⟩⟩
  have hUA : U ⊆ A := inter_subset_left
  let M : (V → ℤˣ) → ℝ := fun σ => Real.exp (signE (cutA Aᶜ K) σ + crossE A (A \ U) K σ) * pairW (cutA A K) ω σ * (sg (σ x) * sg (σ y))
  have hsplit : ∀ σ : V → ℤˣ, crossE A A K σ = crossE A (A \ U) K σ + crossE A U K σ := by
    intro σ
    rw [crossE, crossE, crossE, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => (sum_sdiff hUA).symm
  have hM : ∀ σ : V → ℤˣ, Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ * (sg (σ x) * sg (σ y))
      = M σ * Real.exp (crossE A U K σ) := by
    intro σ
    simp only [M]
    rw [hsplit, ← add_assoc, Real.exp_add (signE (cutA Aᶜ K) σ + crossE A (A \ U) K σ)]; ring
  have hMpos : Pos M := by
    refine ((((pos_exp_signE (cutA_nonneg Aᶜ hK)).mul (pos_exp_crossE A (A \ U) hK zero_le_one)).mul (pos_pairW (cutA_nonneg A hK) ω)).mul
      ((pos_sg x).mul (pos_sg y))).congr fun σ => ?_
    simp only [M]; rw [Real.exp_add, one_mul]
  -- the flip of the signs on `U`
  let κ : V → ℤˣ := fun v => if v ∈ U then -1 else 1
  have hκU : ∀ v ∈ U, ∀ σ : V → ℤˣ, sg ((κ * σ) v) = -sg (σ v) := fun v hv σ => by
    rw [Pi.mul_apply, sg_mul]; simp [κ, hv]
  have hκn : ∀ v ∉ U, ∀ σ : V → ℤˣ, sg ((κ * σ) v) = sg (σ v) := fun v hv σ => by
    rw [Pi.mul_apply, sg_mul]; simp [κ, hv]
  have hAc : ∀ v ∈ Aᶜ, v ∉ U := fun v hv h => (mem_compl.1 hv) (hUA h)
  have hflip : ∀ σ, M (κ * σ) = -M σ := by
    intro σ
    simp only [M]
    have e1 : signE (cutA Aᶜ K) (κ * σ) = signE (cutA Aᶜ K) σ := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases hab : a ∈ Aᶜ ∧ b ∈ Aᶜ
      · rw [hκn a (hAc a hab.1), hκn b (hAc b hab.2)]
      · simp only [cutA, if_neg hab, zero_div, zero_mul]
    have e2 : crossE A (A \ U) K (κ * σ) = crossE A (A \ U) K σ := by
      refine sum_congr rfl fun b hb => sum_congr rfl fun c hc => ?_
      rw [hκn b (hAc b hb), hκn c (mem_sdiff.1 hc).2]
    have e3 : pairW (cutA A K) ω (κ * σ) = pairW (cutA A K) ω σ := by
      refine prod_congr rfl fun p hp => ?_
      by_cases hA : p.1 ∈ A ∧ p.2 ∈ A
      · have hiff : p.1 ∈ U ↔ p.2 ∈ U := by
          have ht : ∀ τ ∈ Cst ω, τ p.1 = τ p.2 := fun τ hτ => (mem_filter.1 hτ).2 p hp
          simp only [hU, mem_inter, hA.1, hA.2, true_and, tied, mem_filter, mem_univ]
          exact ⟨fun h τ hτ => (ht τ hτ).symm.trans (h τ hτ), fun h τ hτ => (ht τ hτ).trans (h τ hτ)⟩
        by_cases h1 : p.1 ∈ U
        · rw [hκU _ h1, hκU _ (hiff.1 h1), neg_mul_neg]
        · rw [hκn _ h1, hκn _ fun h => h1 (hiff.2 h)]
      · simp [cutA, hA]
    rw [e1, e2, e3, hκn x fun h => hx (hUA h), hκU y hyU]; ring
  have hsum0 : ∑ σ, M σ = 0 := by
    have h := Equiv.sum_comp (Equiv.mulLeft κ) M
    simp only [Equiv.coe_mulLeft, hflip, sum_neg_distrib] at h
    linarith
  have h := exp_tangent univ M (crossE A U K) hsum0 fun θ hθ =>
    (((hMpos.mul ((pos_crossE A U hK).mul (pos_crossE A U hK))).mul (pos_exp_crossE A U hK hθ)).congr fun σ => by ring).sum_nonneg
  calc _ = ∑ σ, M σ * Real.exp (crossE A U K σ) := sum_congr rfl fun σ _ => hM σ
    _ ≤ _ := h
    _ = _ := sum_congr rfl fun σ _ => by
      have := hM σ
      calc M σ * crossE A U K σ * Real.exp (crossE A U K σ) = crossE A U K σ * (M σ * Real.exp (crossE A U K σ)) := by ring
        _ = _ := by rw [← this]; ring

/-- **Lieb's inequality for signs, with the far factor cut**: for `x ∉ A` and `y ∈ A`,
`⟨σ x σ y⟩ ≤ ∑_{b ∉ A, c ∈ A} K b c ⟨σ x σ b⟩ ⟨σ c σ y⟩_A`, in unnormalised form. -/
theorem sign_lieb {K : V → V → ℝ} (hKs : ∀ x y, K x y = K y x) (hK : ∀ x y, 0 ≤ K x y) (A : Finset V) {x y : V} (hx : x ∉ A)
    (hy : y ∈ A) :
    Zs K (fun σ => sg (σ x) * sg (σ y)) * Zs (cutA A K) (fun _ => 1)
      ≤ ∑ b ∈ Aᶜ, ∑ c ∈ A, K b c * (Zs K (fun σ => sg (σ x) * sg (σ b)) * Zs (cutA A K) fun σ => sg (σ c) * sg (σ y)) := by
  have h := two_copies_sum hKs A fun σ σ' => ∑ b ∈ Aᶜ, ∑ c ∈ A, K b c * ((sg (σ x) * sg (σ b)) * (sg (σ' c) * sg (σ' y))) - sg (σ x) * sg (σ y)
  have h1 : ∑ σ, ∑ σ', (∑ b ∈ Aᶜ, ∑ c ∈ A, K b c * ((sg (σ x) * sg (σ b)) * (sg (σ' c) * sg (σ' y))) - sg (σ x) * sg (σ y))
        * (Real.exp (signE K σ) * Real.exp (signE (cutA A K) σ'))
      = ∑ b ∈ Aᶜ, ∑ c ∈ A, K b c * (Zs K (fun σ => sg (σ x) * sg (σ b)) * Zs (cutA A K) fun σ => sg (σ c) * sg (σ y))
        - Zs K (fun σ => sg (σ x) * sg (σ y)) * Zs (cutA A K) fun _ => 1 := by
    simp only [sub_mul, sum_sub_distrib]
    congr 1
    · simp only [Zs, sum_mul_sum, mul_sum, sum_mul]
      calc _ = ∑ σ : V → ℤˣ, ∑ b ∈ Aᶜ, ∑ σ' : V → ℤˣ, ∑ c ∈ A, K b c * ((sg (σ x) * sg (σ b)) * (sg (σ' c) * sg (σ' y)))
              * (Real.exp (signE K σ) * Real.exp (signE (cutA A K) σ')) := sum_congr rfl fun σ _ => sum_comm
        _ = ∑ b ∈ Aᶜ, ∑ σ : V → ℤˣ, ∑ σ' : V → ℤˣ, ∑ c ∈ A, K b c * ((sg (σ x) * sg (σ b)) * (sg (σ' c) * sg (σ' y)))
              * (Real.exp (signE K σ) * Real.exp (signE (cutA A K) σ')) := sum_comm
        _ = _ := by
          refine sum_congr rfl fun b _ => ?_
          calc _ = ∑ σ : V → ℤˣ, ∑ c ∈ A, ∑ σ' : V → ℤˣ, K b c * ((sg (σ x) * sg (σ b)) * (sg (σ' c) * sg (σ' y)))
                    * (Real.exp (signE K σ) * Real.exp (signE (cutA A K) σ')) := sum_congr rfl fun σ _ => sum_comm
            _ = ∑ c ∈ A, ∑ σ : V → ℤˣ, ∑ σ' : V → ℤˣ, K b c * ((sg (σ x) * sg (σ b)) * (sg (σ' c) * sg (σ' y)))
                    * (Real.exp (signE K σ) * Real.exp (signE (cutA A K) σ')) := sum_comm
            _ = _ := sum_congr rfl fun c _ => sum_comm.trans (sum_congr rfl fun σ _ => sum_congr rfl fun σ' _ => by ring)
    · simp only [Zs, sum_mul_sum]
      exact sum_congr rfl fun σ _ => sum_congr rfl fun σ' _ => by ring
  have h2 : 0 ≤ ∑ ω : Finset (V × V), ∑ σ, Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ
      * ∑ τ ∈ Cst ω, (∑ b ∈ Aᶜ, ∑ c ∈ A, K b c * ((sg (σ x) * sg (σ b)) * (sg ((σ * τ) c) * sg ((σ * τ) y))) - sg (σ x) * sg (σ y)) := by
    refine Finset.sum_nonneg fun ω _ => ?_
    have e : ∀ σ : V → ℤˣ, ∑ τ ∈ Cst ω, (∑ b ∈ Aᶜ, ∑ c ∈ A, K b c * ((sg (σ x) * sg (σ b)) * (sg ((σ * τ) c) * sg ((σ * τ) y))) - sg (σ x) * sg (σ y))
        = ((Cst ω).card : ℝ) * (crossE A (A ∩ tied ω y) K σ * (sg (σ x) * sg (σ y)) - sg (σ x) * sg (σ y)) := by
      intro σ
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub]
      congr 1
      calc _ = ∑ b ∈ Aᶜ, ∑ c ∈ A, K b c * (sg (σ b) * sg (σ c)) * (sg (σ x) * sg (σ y)) * ∑ τ ∈ Cst ω, sg (τ c) * sg (τ y) := by
            rw [sum_comm]
            refine sum_congr rfl fun b _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun c _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun τ _ => ?_
            rw [Pi.mul_apply, Pi.mul_apply, sg_mul, sg_mul]; ring
        _ = _ := by
            simp only [sum_Cst]
            rw [crossE, sum_mul, mul_sum]
            refine sum_congr rfl fun b _ => ?_
            rw [sum_mul, mul_sum, ← sum_filter_add_sum_filter_not A (fun c => c ∈ tied ω y)]
            rw [sum_eq_zero (s := A.filter fun c => c ∉ tied ω y) fun c hc => by rw [if_neg (mem_filter.1 hc).2, mul_zero], add_zero,
              filter_mem_eq_inter]
            refine sum_congr rfl fun c hc => ?_
            rw [if_pos (mem_inter.1 hc).2]; ring
    simp only [e]
    have hb := tied_bound hK A ω hx hy
    have e2 : ∑ σ : V → ℤˣ, Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ
        * (((Cst ω).card : ℝ) * (crossE A (A ∩ tied ω y) K σ * (sg (σ x) * sg (σ y)) - sg (σ x) * sg (σ y)))
        = ((Cst ω).card : ℝ) * (∑ σ : V → ℤˣ, Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ *
            (crossE A (A ∩ tied ω y) K σ * (sg (σ x) * sg (σ y)))
          - ∑ σ : V → ℤˣ, Real.exp (signE (cutA Aᶜ K) σ + crossE A A K σ) * pairW (cutA A K) ω σ * (sg (σ x) * sg (σ y))) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun σ _ => by ring
    rw [e2]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hb)
  linarith [h, h1, h2]

/-- A product of two signs has a mean `≥ 0`. -/
theorem sign_nonneg {K : V → V → ℝ} (hK : ∀ x y, 0 ≤ K x y) (x y : V) : 0 ≤ Zs K fun σ => sg (σ x) * sg (σ y) :=
  (((pos_sg x).mul (pos_sg y)).mul (pos_exp_signE hK)).sum_nonneg

theorem Zs_one_pos (K : V → V → ℝ) : 0 < Zs K fun _ => 1 :=
  Finset.sum_pos (fun σ _ => by rw [one_mul]; exact Real.exp_pos _) univ_nonempty

end RH.RotorGap
