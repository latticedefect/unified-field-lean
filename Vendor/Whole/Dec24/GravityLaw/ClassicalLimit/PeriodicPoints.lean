import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Branches
import Vendor.Whole.Dec22.HartnollAdelic.GaussMeasure

/-!
# Words are periodic points of the Gauss map

* `wordEquiv`: for `n ≥ 1` the words of length `n` are in bijection with the points of `(0, 1)` fixed by the `n`-th iterate of
  `RH.BilliardBound.gaussMap`, the word going to its fixed point.
* `den_eq_mult`: the denominator of a word at its fixed point is `mult n x = ∏_{i<n} 1/(Tⁱx)`.
* `sum_mult_le`: `∑ mult n x ^ {−2} ≤ 2` over these points, from the tree's fixed point `mayer 1 (1/(1+·)) = 1/(1+·)`.
* `two_pow_le_mult`: `2^{⌊n/2⌋} ≤ mult n x`.

On the proof path: this reads the trace of the transfer operator on the closed orbits of the billiard's era map, and gives the
bounds under which the sum over closed orbits converges.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology
open Filter Set RH.BilliardBound

/-- The product of the reciprocals along `n` steps of the orbit. -/
def mult (n : ℕ) (x : ℝ) : ℝ := ∏ i ∈ Finset.range n, (gaussMap^[i] x)⁻¹

theorem gaussMap_mem (x : ℝ) : gaussMap x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem gaussMap_zero : gaussMap 0 = 0 := by simp [gaussMap]

theorem iterate_zero_gauss (n : ℕ) : gaussMap^[n] 0 = 0 := Function.iterate_fixed gaussMap_zero n

/-- The orbit of a periodic point of `(0, 1)` stays in `(0, 1)`. -/
theorem orbit_mem {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hf : gaussMap^[n] x = x) (i : ℕ) :
    gaussMap^[i] x ∈ Ioo (0 : ℝ) 1 := by
  have h1 : gaussMap^[i] x ∈ Ico (0 : ℝ) 1 := by
    cases i with
    | zero => exact ⟨hx.1.le, hx.2⟩
    | succ i => rw [Function.iterate_succ_apply']; exact gaussMap_mem _
  refine ⟨lt_of_le_of_ne h1.1 fun h0 => ?_, h1.2⟩
  have h2 : gaussMap^[n * (i + 1)] x = x := (Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt gaussMap n x from hf) (i + 1))
  have h3 : i ≤ n * (i + 1) := by nlinarith [Nat.one_le_iff_ne_zero.2 hn]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h3
  rw [hj, add_comm, Function.iterate_add_apply, ← h0, iterate_zero_gauss] at h2
  exact hx.1.ne h2

theorem letter_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (m : ℕ) : (x + (m + 1))⁻¹ ∈ Ioo (0 : ℝ) 1 := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have := hx.1
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- The Gauss map undoes the word. -/
theorem iterate_psiR (l : List ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : gaussMap^[l.length] (psiR l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons m l ih =>
    rw [List.length_cons, Function.iterate_succ_apply', psiR, ih (letter_mem hx m)]
    exact gaussMap_inv_add hx.1.le hx.2 m

theorem den_eq_mult' (l : List ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : den l x = mult l.length (psiR l x) := by
  induction l generalizing x with
  | nil => simp [den, mult]
  | cons m l ih =>
    have h1 := ih (letter_mem hx m)
    rw [mult] at h1 ⊢
    rw [List.length_cons, Finset.prod_range_succ, psiR, iterate_psiR l (letter_mem hx m), inv_inv, ← h1, den]
    ring

/-- **The denominator of a word at its fixed point.** -/
theorem den_eq_mult {l : List ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hf : psiR l x = x) : den l x = mult l.length x := by
  rw [den_eq_mult' l hx, hf]

/-- The word is read off the orbit. -/
theorem word_injective {l l' : List ℕ} (h : l.length = l'.length) {x x' : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx' : x' ∈ Ioo (0 : ℝ) 1) (hp : psiR l x = psiR l' x') : l = l' ∧ x = x' := by
  induction l generalizing l' x x' with
  | nil =>
    have : l' = [] := List.length_eq_zero_iff.1 h.symm
    subst this
    exact ⟨rfl, hp⟩
  | cons m l ih =>
    cases l' with
    | nil => simp at h
    | cons m' l' =>
      obtain ⟨h1, h2⟩ := ih (l' := l') (by simpa using h) (letter_mem hx m) (letter_mem hx' m') hp
      have h3 : x = x' := by
        have := congrArg gaussMap h2
        rwa [gaussMap_inv_add hx.1.le hx.2, gaussMap_inv_add hx'.1.le hx'.2] at this
      subst h3
      have h4 := inv_injective h2
      have h5 : (m : ℝ) = m' := by linarith
      exact ⟨by rw [Nat.cast_injective h5, h1], rfl⟩

/-- Every orbit staying in `(0, 1)` for `n` steps comes from a word of length `n`. -/
theorem exists_word (n : ℕ) {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) :
    ∃ l : List ℕ, l.length = n ∧ psiR l (gaussMap^[n] x) = x := by
  induction n with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨l, h1, h2⟩ := ih
    set y := gaussMap^[n] x with hy
    have hy1 := hx n
    rw [← hy] at hy1
    have h3 : 1 < y⁻¹ := (one_lt_inv₀ hy1.1).2 hy1.2
    have h4 : 1 ≤ ⌊y⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast h3.le)
    refine ⟨(⌊y⁻¹⌋₊ - 1) :: l, by simp [h1], ?_⟩
    rw [Function.iterate_succ_apply', ← hy, psiR]
    have h5 : gaussMap y + (((⌊y⁻¹⌋₊ - 1 : ℕ) : ℝ) + 1) = y⁻¹ := by
      rw [Nat.cast_sub h4, gaussMap, ← Int.self_sub_floor, ← Int.natCast_floor_eq_floor (by linarith : 0 ≤ y⁻¹)]
      push_cast
      ring
    rw [h5, inv_inv, h2]

/-- The points of `(0, 1)` fixed by the `n`-th iterate of the Gauss map. -/
def Fix (n : ℕ) : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ gaussMap^[n] x = x}

theorem ofFn_ne_nil {n : ℕ} (hn : n ≠ 0) (w : Fin n → ℕ) : List.ofFn w ≠ [] := fun h => by
  have := congrArg List.length h
  simp at this
  exact hn this

/-- The fixed point of a word. -/
def fixPt {n : ℕ} (hn : n ≠ 0) (w : Fin n → ℕ) : ℝ := (exists_fixed (ofFn_ne_nil hn w)).choose

theorem fixPt_mem {n : ℕ} (hn : n ≠ 0) (w : Fin n → ℕ) : fixPt hn w ∈ Ioo (0 : ℝ) 1 :=
  (exists_fixed (ofFn_ne_nil hn w)).choose_spec.1

theorem psiR_fixPt {n : ℕ} (hn : n ≠ 0) (w : Fin n → ℕ) : psiR (List.ofFn w) (fixPt hn w) = fixPt hn w :=
  (exists_fixed (ofFn_ne_nil hn w)).choose_spec.2

/-- **Words of length `n ≥ 1` are the points of `(0, 1)` of period `n`.** -/
def wordEquiv {n : ℕ} (hn : n ≠ 0) : (Fin n → ℕ) ≃ Fix n :=
  Equiv.ofBijective
    (fun w => ⟨fixPt hn w, fixPt_mem hn w, by
      have := iterate_psiR (List.ofFn w) (fixPt_mem hn w)
      rwa [psiR_fixPt, List.length_ofFn] at this⟩)
    ⟨fun w w' h => by
      have h1 : fixPt hn w = fixPt hn w' := congrArg Subtype.val h
      have h2 := word_injective (l := List.ofFn w) (l' := List.ofFn w') (by simp) (fixPt_mem hn w) (fixPt_mem hn w')
        (by rw [psiR_fixPt, psiR_fixPt, h1])
      exact List.ofFn_injective h2.1,
    fun x => by
      obtain ⟨l, h1, h2⟩ := exists_word n (orbit_mem hn x.2.1 x.2.2)
      rw [x.2.2] at h2
      subst h1
      refine ⟨l.get, Subtype.ext ?_⟩
      have h3 := psiR_fixPt hn l.get
      have h4 := iterate_psiR (List.ofFn l.get) (fixPt_mem hn l.get)
      show fixPt hn l.get = x
      rw [List.ofFn_get] at h3
      have hl : l ≠ [] := fun h => hn (by simp [h])
      have h5 := fixed_unique hl x.2.1.1 (by rw [psi_ofReal, h2]) (z := (fixPt hn l.get : ℂ))
        (by have := (fixPt_mem hn l.get).1; simp; linarith) (by rw [psi_ofReal, h3])
      exact_mod_cast h5⟩

theorem wordEquiv_apply {n : ℕ} (hn : n ≠ 0) (w : Fin n → ℕ) : (wordEquiv hn w : ℝ) = fixPt hn w := rfl

/-! ## Bounds along the orbits -/

theorem mult_pos {n : ℕ} {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) : 0 < mult n x :=
  Finset.prod_pos fun i _ => inv_pos.2 (hx i).1

theorem mult_add (a b : ℕ) (x : ℝ) : mult (a + b) x = mult a x * mult b (gaussMap^[a] x) := by
  rw [mult, Finset.prod_range_add, mult, mult]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← Function.iterate_add_apply, add_comm]

/-- Two steps of the orbit contract by at least `2`. -/
theorem mul_gauss_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : x * gaussMap x ≤ 1 / 2 := by
  have h1 : 1 < x⁻¹ := (one_lt_inv₀ hx.1).2 hx.2
  have h2 : (1 : ℤ) ≤ ⌊x⁻¹⌋ := Int.le_floor.2 (by exact_mod_cast h1.le)
  have h3 : (1 : ℝ) ≤ ⌊x⁻¹⌋ := by exact_mod_cast h2
  have h4 := gaussMap_mem x
  have h5 : x⁻¹ = gaussMap x + ⌊x⁻¹⌋ := by rw [gaussMap, Int.fract_add_floor]
  have h6 : x * (gaussMap x + ⌊x⁻¹⌋) = 1 := by rw [← h5, mul_inv_cancel₀ hx.1.ne']
  nlinarith [mul_le_mul_of_nonneg_left h3 hx.1.le, mul_lt_mul_of_pos_left h4.2 hx.1]

theorem mult_two {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) : 2 ≤ mult 2 x := by
  have h1 := mul_gauss_le (hx 0)
  have h0 := (hx 0).1
  have h2 := (hx 1).1
  simp only [Function.iterate_zero, id, Function.iterate_one] at h0 h1 h2
  rw [mult, Finset.prod_range_succ, Finset.prod_range_one, Function.iterate_zero, id, Function.iterate_one, ← mul_inv,
    le_inv_comm₀ two_pos (mul_pos h0 h2)]
  linarith

theorem orbit_shift {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) (a : ℕ) (i : ℕ) :
    gaussMap^[i] (gaussMap^[a] x) ∈ Ioo (0 : ℝ) 1 := by
  rw [← Function.iterate_add_apply]; exact hx _

theorem one_le_mult (n : ℕ) {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) : 1 ≤ mult n x :=
  Finset.one_le_prod₀ fun i _ => (one_le_inv₀ (hx i).1).2 (hx i).2.le

/-- **The multiplier grows geometrically.** -/
theorem two_pow_le_mult (k r : ℕ) {x : ℝ} (hx : ∀ i, gaussMap^[i] x ∈ Ioo (0 : ℝ) 1) : 2 ^ k ≤ mult (2 * k + r) x := by
  induction k generalizing x with
  | zero => simpa using one_le_mult r hx
  | succ k ih =>
    rw [show 2 * (k + 1) + r = 2 + (2 * k + r) by ring, mult_add, pow_succ']
    exact mul_le_mul (mult_two hx) (ih (orbit_shift hx 2)) (by positivity) (zero_le_two.trans (mult_two hx))

/-- The multiplier of a periodic point is at least `3/2`. -/
theorem three_halves_le_mult {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ∈ Fix n) : 3 / 2 ≤ mult n x := by
  have h := orbit_mem hn hx.1 hx.2
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    have h3 := hx.2
    have h0 := hx.1.1
    rw [Function.iterate_one] at h3
    have h4 := mul_gauss_le hx.1
    rw [h3] at h4
    have h5 : 1 < x⁻¹ := (one_lt_inv₀ h0).2 hx.1.2
    have h6 : (1 : ℤ) ≤ ⌊x⁻¹⌋ := Int.le_floor.2 (by exact_mod_cast h5.le)
    have h7 : (1 : ℝ) ≤ ⌊x⁻¹⌋ := by exact_mod_cast h6
    have h8 : x⁻¹ = x + ⌊x⁻¹⌋ := by
      have := Int.fract_add_floor x⁻¹
      rw [show Int.fract x⁻¹ = x from h3] at this
      exact this.symm
    have h9 : x * (x + ⌊x⁻¹⌋) = 1 := by rw [← h8, mul_inv_cancel₀ h0.ne']
    rw [mult, Finset.prod_range_one, Function.iterate_zero, id, le_inv_comm₀ (by norm_num) h0]
    nlinarith [mul_le_mul_of_nonneg_left h7 h0.le]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h2
    have := two_pow_le_mult 1 r h
    norm_num at this
    linarith

/-! ## The invariant density bounds the sum over the words -/

theorem den_affine (l : List ℕ) : ∃ q q' : ℝ, 0 ≤ q ∧ 0 ≤ q' ∧ ∀ x : ℝ, 0 ≤ x → den l x = q' * x + q := by
  induction l with
  | nil => exact ⟨1, 0, zero_le_one, le_rfl, fun x _ => by simp [den]⟩
  | cons m l ih =>
    obtain ⟨q, q', h1, h2, h3⟩ := ih
    refine ⟨q * (m + 1) + q', q, by positivity, h1, fun x hx => ?_⟩
    have h4 : (0 : ℝ) < x + (m + 1) := by positivity
    rw [den, h3 _ (by positivity)]
    field_simp
    ring

theorem den_zero_le (l : List ℕ) {x : ℝ} (hx : 0 ≤ x) : den l 0 ≤ den l x := by
  obtain ⟨q, q', _, h2, h3⟩ := den_affine l
  rw [h3 0 le_rfl, h3 x hx]
  nlinarith

/-- The tree's fixed point of `mayer 1`, on the reals. -/
theorem hasSum_gauss {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun m : ℕ => ((x + (m + 1)) ^ 2)⁻¹ * (1 / (1 + (x + (m + 1))⁻¹))) (1 / (1 + x)) := by
  have h := mayer_one_gauss (z := (x : ℂ)) (by simpa using hx)
  unfold mayer at h
  have hne : (1 : ℂ) / (1 + x) ≠ 0 := by
    have : (1 : ℝ) + x ≠ 0 := by positivity
    exact one_div_ne_zero (by exact_mod_cast this)
  have hs : Summable fun n : ℕ => ((x : ℂ) + (n + 1)) ^ (-(2 * (1 : ℂ))) * (fun w => 1 / (1 + w)) ((x : ℂ) + (n + 1))⁻¹ := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at h
    exact hne h.symm
  have h2 := hs.hasSum
  rw [h] at h2
  rw [← Complex.hasSum_ofReal]
  push_cast
  refine h2.congr_fun fun m => ?_
  rw [mul_one, Complex.cpow_neg, Complex.cpow_two]

/-- The words of length `n` carry the invariant density: `∑_w den_w(x)^{−2} h(ψ_w x) = h(x)`, `h = 1/(1 + ·)`. -/
theorem hasSum_density (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun w : Fin n → ℕ => (den (List.ofFn w) x ^ 2)⁻¹ * (1 / (1 + psiR (List.ofFn w) x))) (1 / (1 + x)) := by
  induction n generalizing x with
  | zero =>
    have : (fun w : Fin 0 → ℕ => (den (List.ofFn w) x ^ 2)⁻¹ * (1 / (1 + psiR (List.ofFn w) x))) = fun _ => 1 / (1 + x) := by
      funext w; simp [den, psiR]
    rw [this]
    exact hasSum_unique (fun _ : Fin 0 → ℕ => 1 / (1 + x))
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).hasSum_iff]
    set F : ℕ × (Fin n → ℕ) → ℝ := fun p => ((x + (p.1 + 1)) ^ 2)⁻¹ *
      ((den (List.ofFn p.2) (x + (p.1 + 1))⁻¹ ^ 2)⁻¹ * (1 / (1 + psiR (List.ofFn p.2) (x + (p.1 + 1))⁻¹))) with hF
    have e : ((fun w : Fin (n + 1) → ℕ => (den (List.ofFn w) x ^ 2)⁻¹ * (1 / (1 + psiR (List.ofFn w) x))) ∘
        (Fin.consEquiv fun _ : Fin (n + 1) => ℕ)) = F := by
      funext p
      simp [hF, Fin.consEquiv, List.ofFn_succ, den, psiR, mul_pow]
      ring
    rw [e]
    have h1 : ∀ m : ℕ, HasSum (fun w => F (m, w)) (((x + (m + 1)) ^ 2)⁻¹ * (1 / (1 + (x + (m + 1))⁻¹))) := fun m =>
      (ih (x := (x + (m + 1))⁻¹) (by positivity)).mul_left _
    have h0 : 0 ≤ F := fun p => by
      have h3 : 0 ≤ psiR (List.ofFn p.2) (x + (p.1 + 1))⁻¹ := psiR_nonneg (by positivity)
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (by positivity))
    have hs : Summable F := by
      refine (summable_prod_of_nonneg h0).2 ⟨fun m => (h1 m).summable, ?_⟩
      exact (hasSum_gauss hx).summable.congr fun m => (h1 m).tsum_eq.symm
    have h4 := hs.hasSum.prod_fiberwise h1
    rw [← h4.unique (hasSum_gauss hx)]
    exact hs.hasSum

/-- **`∑ mult n x ^ {−2} ≤ 2` over the points of period `n`.** -/
theorem summable_mult {n : ℕ} (hn : n ≠ 0) :
    (Summable fun x : Fix n => (mult n x ^ 2)⁻¹) ∧ ∑' x : Fix n, (mult n x ^ 2)⁻¹ ≤ 2 := by
  have h0 := hasSum_density n (le_refl (0 : ℝ))
  have h1 : ∀ w : Fin n → ℕ, (mult n (wordEquiv hn w) ^ 2)⁻¹ ≤
      2 * ((den (List.ofFn w) 0 ^ 2)⁻¹ * (1 / (1 + psiR (List.ofFn w) 0))) := by
    intro w
    have h2 := den_eq_mult (fixPt_mem hn w) (psiR_fixPt hn w)
    rw [List.length_ofFn] at h2
    rw [wordEquiv_apply, ← h2]
    have h3 := den_zero_le (List.ofFn w) (fixPt_mem hn w).1.le
    have h4 := den_ge_one (l := List.ofFn w) (le_refl (0 : ℝ))
    have h5 : psiR (List.ofFn w) 0 ≤ 1 := psiR_le_one ⟨le_rfl, zero_le_one⟩
    have h6 : 0 ≤ psiR (List.ofFn w) 0 := psiR_nonneg le_rfl
    have h7 : (1 : ℝ) / 2 ≤ 1 / (1 + psiR (List.ofFn w) 0) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have h8 : (den (List.ofFn w) (fixPt hn w) ^ 2)⁻¹ ≤ (den (List.ofFn w) 0 ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h3 2)
    have h9 : 0 ≤ (den (List.ofFn w) 0 ^ 2)⁻¹ := by positivity
    nlinarith
  have h2 : Summable fun w : Fin n → ℕ => (mult n (wordEquiv hn w) ^ 2)⁻¹ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) h1 (h0.summable.mul_left 2)
  refine ⟨(wordEquiv hn).summable_iff.1 h2, ?_⟩
  rw [← (wordEquiv hn).tsum_eq]
  refine (h2.tsum_le_tsum h1 (h0.summable.mul_left 2)).trans ?_
  rw [tsum_mul_left, h0.tsum_eq]
  norm_num

end RH.GravityLaw.ClassicalLimit
