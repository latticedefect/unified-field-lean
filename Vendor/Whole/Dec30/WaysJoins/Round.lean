import Vendor.Whole.Dec30.ThesisDirac.WaysEinstein
import Vendor.Whole.Dec29.DimensionVelocity.Rungs
import Vendor.Whole.Nov11.FourD

/-!
# Einstein's weak equation on a set of equal vectors: when it holds, and what it takes to come from an action

Tom, 2026-12-30: "please eserach rigoursly for things to join onto , everywhr and broadly".

One number along each vector to a neighbour is the whole of Einstein's weak equation, as soon as those numbers determine a tensor. If the vectors are also round up to the fourth power, the equation is the change of an action.

**Used by name.** `RH.DimensionVelocity.Round4` (the second and fourth moments of the sphere, in any dimension), `sum_quad_sq`, `mean_sq_half`, `typ`; `ways_pair`, `ways_four`, `third_is_einstein`, `third_keeps` (the case of the 24 ways).

* **`einstein_on_perfect`**: for vectors `x` of length² `r` in `n` dimensions whose values `x·H·x` determine every symmetric tensor: `Ric(x,x) − 2/(n+2) r tr Ric = κ (T(x,x) − 1/(n+2) r tr T)` on all of them exactly if `Ric − ½ tr Ric = κ T`. **`perfect`**, `einstein_on_round`: round sets are such.
* **`action_on_round`**: on a round set the left side, summed against a change `H` of the metric, is `H·(Ric − ½ tr Ric)` times a number, for `2/(n+2)`. **`number_is_velocity`**: that number is the mean of the square of `vel` over the set, the relative difference of what is kept and what is hidden of a vector when half of the dimensions are hidden: `⅓` in four dimensions, `⅕` in eight.
* **`ways_round`**: the 24 ways are round. **`space_perfect`**, **`space_carries`**: the 12 ways in space determine every tensor of space, and carry Einstein's weak equation of three dimensions. **`space_needs_time`**: but they are not round; the 12 that go in time make up what they lack.

**What it teaches.** Any perfect set of neighbours carries the equation (Voronoi's word: a lattice is perfect if its shortest vectors determine every quadratic form). What roundness adds is that the equation is the change of one action, and that the load adds up to the stress that is lost (`third_keeps`). In space alone no lattice has round nearest neighbours (known: Venkov's strongly perfect lattices begin after dimension 2 with dimension 4), and the 12 neighbours of a cell are round only at the golden turn of the jitterbug, where they are no lattice (`RH.Jitterbug.isDesign_four_iff`). Several shells together can be: `YangMills.HorizonFlip.cubic_hexagonal_cancel`. The ways in time do it with one. The same fact makes the 24 ways the lattice on which a gas flows by Navier and Stokes (d'Humières, Lallemand and Frisch 1986, who went to four dimensions for it): there the tensor is the flux of momentum.

**Triviality check.** Linear algebra once the set is perfect. `number_is_velocity` is `mean_sq_half` beside `action_on_round`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Finset Matrix RH.DimensionVelocity
attribute [-instance] Classical.decEq Classical.propDecidable

variable {ι : Type*} {n : ℕ} {S : Finset ι} {x : ι → Fin n → ℝ} {r : ℝ}

/-! ## 1. A round set of vectors, in any dimension -/

/-- Two tensors on a round set. -/
theorem sum_quad_mul (h : Round4 S x r) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ∑ i ∈ S, (x i ⬝ᵥ (A *ᵥ x i)) * (x i ⬝ᵥ (B *ᵥ x i)) = S.card * r ^ 2 / (n * (n + 2)) * (A.trace * B.trace + 2 * (A * B).trace) := by
  have s := h.sum_quad_sq (A + B); have a := h.sum_quad_sq A; have b := h.sum_quad_sq B
  have e : ∑ i ∈ S, (x i ⬝ᵥ ((A + B) *ᵥ x i)) ^ 2 = ∑ i ∈ S, (x i ⬝ᵥ (A *ᵥ x i)) ^ 2 + 2 * ∑ i ∈ S, (x i ⬝ᵥ (A *ᵥ x i)) * (x i ⬝ᵥ (B *ᵥ x i)) + ∑ i ∈ S, (x i ⬝ᵥ (B *ᵥ x i)) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [add_mulVec, dotProduct_add]; ring
  rw [e, a, b] at s
  simp only [transpose_add, hA, hB, Matrix.add_mul, Matrix.mul_add, trace_add, trace_mul_comm B A] at s
  linarith

/-- **A round set is perfect** in Voronoi's sense: its directions determine every symmetric tensor. -/
theorem perfect (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (z : ∀ i ∈ S, x i ⬝ᵥ (H *ᵥ x i) = 0) : H = 0 := by
  have hn := h.pos hS hr
  have c : (0 : ℝ) < S.card * r ^ 2 / (n * (n + 2)) := by have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
                                                          positivity
  have s := h.sum_quad_sq H
  rw [sum_congr rfl fun i hi => by rw [z i hi]] at s
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at s
  have t : (H * Hᵀ).trace = ∑ a, ∑ b, H a b ^ 2 := by simp [trace, mul_apply, sq]
  have t' : (H * H).trace = ∑ a, ∑ b, H a b ^ 2 := by rw [← t, hH]
  rw [t, t'] at s
  have p : 0 ≤ ∑ a, ∑ b, H a b ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have q : ∑ a, ∑ b, H a b ^ 2 = 0 := by
    rcases mul_eq_zero.1 s.symm with h0 | h0
    · exact absurd h0 c.ne'
    · nlinarith [sq_nonneg H.trace]
  ext a b
  have := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg (H a b)).1 q a (mem_univ a)
  have := (sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (H a b)).1 this b (mem_univ b)
  simpa using this

theorem quad_one (hx : ∀ i ∈ S, x i ⬝ᵥ x i = r) {i : ι} (hi : i ∈ S) (c : ℝ) : x i ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x i) = c * r := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, hx i hi, smul_eq_mul]

/-- **Einstein's weak equation on a perfect set of equal vectors, in every dimension.** If the values `x·H·x` determine every symmetric tensor and all vectors have length² `r`, then `Ric(x,x) − 2/(n+2) · r tr Ric = κ (T(x,x) − 1/(n+2) · r tr T)` on all of them exactly if `Ric − ½ tr Ric = κ T`. -/
theorem einstein_on_perfect (hn : (0 : ℝ) < n) (hx : ∀ i ∈ S, x i ⬝ᵥ x i = r) (pf : ∀ H : Matrix (Fin n) (Fin n) ℝ, Hᵀ = H → (∀ i ∈ S, x i ⬝ᵥ (H *ᵥ x i) = 0) → H = 0) {Ric T : Matrix (Fin n) (Fin n) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    (∀ i ∈ S, x i ⬝ᵥ (Ric *ᵥ x i) - 2 / (n + 2) * r * Ric.trace = κ * (x i ⬝ᵥ (T *ᵥ x i) - 1 / (n + 2) * r * T.trace)) ↔ Ric - (1 / 2 * Ric.trace) • (1 : Matrix (Fin n) (Fin n) ℝ) = κ • T := by
  have n2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have t1 : (1 : Matrix (Fin n) (Fin n) ℝ).trace = n := by simp
  constructor
  · intro e
    set l := (2 * Ric.trace - κ * T.trace) / (n + 2) with hl
    have z := pf (Ric - κ • T - l • 1) (by simp only [transpose_sub, transpose_smul, transpose_one, hR, hT]) fun i hi => by
      rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, quad_one hx hi, smul_mulVec, dotProduct_smul, smul_eq_mul, hl]
      have := e i hi
      have w : (2 * Ric.trace - κ * T.trace) / (n + 2) * r = 2 / (n + 2) * r * Ric.trace - κ * (1 / (n + 2) * r * T.trace) := by ring
      rw [w]; linarith
    have t := congrArg Matrix.trace z
    rw [trace_sub, trace_sub, trace_smul, trace_smul, t1, trace_zero, smul_eq_mul, smul_eq_mul] at t
    have l2 : l * (n + 2) = 2 * Ric.trace - κ * T.trace := by rw [hl]; field_simp
    have : l = 1 / 2 * Ric.trace := by linarith
    rw [← this]; have w := sub_eq_zero.1 z; rw [sub_eq_iff_eq_add] at w ⊢; rw [w, add_comm]
  · intro e i hi
    have t := congrArg Matrix.trace e
    rw [trace_sub, trace_smul, trace_smul, t1, smul_eq_mul, smul_eq_mul] at t
    have q := congrArg (fun M => x i ⬝ᵥ (M *ᵥ x i)) e
    simp only [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hx i hi] at q
    have k : κ * T.trace = Ric.trace * (1 - n / 2) := by linarith
    have w : κ * (x i ⬝ᵥ T *ᵥ x i - 1 / (n + 2) * r * T.trace) = κ * (x i ⬝ᵥ T *ᵥ x i) - 1 / (n + 2) * r * (κ * T.trace) := by ring
    rw [w, ← q, k]; field_simp; ring

/-- So on every round set. -/
theorem einstein_on_round (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {Ric T : Matrix (Fin n) (Fin n) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    (∀ i ∈ S, x i ⬝ᵥ (Ric *ᵥ x i) - 2 / (n + 2) * r * Ric.trace = κ * (x i ⬝ᵥ (T *ᵥ x i) - 1 / (n + 2) * r * T.trace)) ↔ Ric - (1 / 2 * Ric.trace) • (1 : Matrix (Fin n) (Fin n) ℝ) = κ • T :=
  einstein_on_perfect (h.pos hS hr) h.norm (fun _ hH z => perfect h hS hr hH z) hR hT κ

/-- **The number of Einstein's action in every dimension**: against a change `H` of the metric `Ric(x,x) − b r tr Ric`, summed over the set, is `H·(Ric − ½ tr Ric)` times a number exactly for `b = 2/(n+2)`. -/
theorem action_on_round (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {H Ric : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (hR : Ricᵀ = Ric) (b : ℝ) :
    ∑ i ∈ S, (x i ⬝ᵥ (H *ᵥ x i)) * (x i ⬝ᵥ (Ric *ᵥ x i) - b * r * Ric.trace) = 2 * (S.card * r ^ 2 / (n * (n + 2))) * ((H * Ric).trace - 1 / 2 * H.trace * Ric.trace) + S.card * r ^ 2 / n * (2 / (n + 2) - b) * (H.trace * Ric.trace) := by
  have hn := h.pos hS hr
  have e : ∑ i ∈ S, (x i ⬝ᵥ (H *ᵥ x i)) * (x i ⬝ᵥ (Ric *ᵥ x i) - b * r * Ric.trace) = ∑ i ∈ S, (x i ⬝ᵥ (H *ᵥ x i)) * (x i ⬝ᵥ (Ric *ᵥ x i)) - b * r * Ric.trace * ∑ i ∈ S, x i ⬝ᵥ (H *ᵥ x i) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e, sum_quad_mul h hH hR, h.sum_quad]; field_simp; ring

/-- **That number is a mean square velocity.** Hide any half of the dimensions. The mean over the set of the square of `vel`, the relative difference of what is kept and what is hidden of a vector, is the number at the trace for which the sum is the change of Einstein's action. -/
theorem number_is_velocity (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) (half : P.rank = (1 - P).rank) {H Ric : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (hR : Ricᵀ = Ric) :
    ∑ i ∈ S, (x i ⬝ᵥ (H *ᵥ x i)) * (x i ⬝ᵥ (Ric *ᵥ x i) - (∑ i ∈ S, vel P (x i) ^ 2) / S.card * r * Ric.trace) = 2 * (S.card * r ^ 2 / (n * (n + 2))) * ((H * Ric).trace - 1 / 2 * H.trace * Ric.trace) := by
  rw [(mean_sq_half h hS hr hP half).2, action_on_round h hS hr hH hR]; ring

theorem star_nodup : RH.FourD.hurwitzStar.Nodup := by decide +kernel

/-! ## 2. The ways -/


/-- The 24 ways are round. -/
theorem ways_round : Round4 RH.ThesisDirac.ways (fun v a => ((v a : ℤ) : ℝ)) 2 := by
  refine ⟨fun v hv => ?_, fun a b => ?_, fun a b c d => ?_⟩
  · have : ∑ i, v i * v i = 2 := (by decide +kernel : ∀ v ∈ RH.ThesisDirac.ways, ∑ i, v i * v i = 2) v hv
    rw [dotProduct]; exact_mod_cast this
  · have := RH.ThesisDirac.ways_pair a b
    have e : ∑ v ∈ RH.ThesisDirac.ways, ((v a : ℤ) : ℝ) * ((v b : ℤ) : ℝ) = if a = b then 12 else 0 := by exact_mod_cast this
    rw [e, RH.ThesisDirac.ways_card, one_apply]; split_ifs <;> norm_num
  · have := RH.ThesisDirac.ways_four a b c d
    have e : ∑ v ∈ RH.ThesisDirac.ways, ((v a : ℤ) : ℝ) * ((v b : ℤ) : ℝ) * (((v c : ℤ) : ℝ) * ((v d : ℤ) : ℝ)) = 4 * ((if a = b then 1 else 0) * (if c = d then 1 else 0) + (if a = c then 1 else 0) * (if b = d then 1 else 0) + (if a = d then 1 else 0) * (if b = c then 1 else 0)) := by exact_mod_cast this
    rw [e, RH.ThesisDirac.ways_card]; simp only [one_apply]; norm_num

/-! ## 3. Space alone is not round -/

/-- **The twelve ways in space are not round, and the twelve that go in time make them so.** With all 24 ways the fourth moments over the axes of space are `4·(3, 1)`, the sphere's three to one. Without those that go in time they are `8` and `4`. -/
theorem space_needs_time : (∀ i j : Fin 3, ∑ v ∈ RH.ThesisDirac.ways, v i.succ ^ 2 * v j.succ ^ 2 = if i = j then 12 else 4) ∧
    ∀ i j : Fin 3, ∑ v ∈ RH.ThesisDirac.ways with v 0 = 0, v i.succ ^ 2 * v j.succ ^ 2 = if i = j then 8 else 4 := by constructor <;> decide +kernel

/-- The twelve ways in space determine every symmetric tensor of space. -/
theorem space_perfect {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : Hᵀ = H) (z : ∀ v ∈ RH.ThesisDirac.ways.filter fun v => v 0 = 0, (fun i : Fin 3 => ((v i.succ : ℤ) : ℝ)) ⬝ᵥ (H *ᵥ fun i : Fin 3 => ((v i.succ : ℤ) : ℝ)) = 0) : H = 0 := by
  have q := fun (a b c : ℤ) (hv : ![0, a, b, c] ∈ RH.ThesisDirac.ways.filter fun v => v 0 = 0) => z ![0, a, b, c] hv
  have p1 := q 1 1 0 (by decide); have m1 := q 1 (-1) 0 (by decide); have p2 := q 1 0 1 (by decide); have m2 := q 1 0 (-1) (by decide); have p3 := q 0 1 1 (by decide); have m3 := q 0 1 (-1) (by decide)
  have s : ∀ i j, H i j = H j i := fun i j => (congrFun (congrFun hH j) i).symm ▸ rfl
  simp [dotProduct, mulVec, Fin.sum_univ_three] at p1 m1 p2 m2 p3 m3
  have a := s 1 0; have b := s 2 0; have c := s 2 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **So the twelve in space carry Einstein's weak equation of three dimensions**, though they are not round: for that a set need only be perfect. -/
theorem space_carries {Ric T : Matrix (Fin 3) (Fin 3) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    (∀ v ∈ RH.ThesisDirac.ways.filter fun v => v 0 = 0, (fun i : Fin 3 => ((v i.succ : ℤ) : ℝ)) ⬝ᵥ (Ric *ᵥ fun i : Fin 3 => ((v i.succ : ℤ) : ℝ)) - 2 / ((3 : ℕ) + 2) * 2 * Ric.trace
      = κ * ((fun i : Fin 3 => ((v i.succ : ℤ) : ℝ)) ⬝ᵥ (T *ᵥ fun i : Fin 3 => ((v i.succ : ℤ) : ℝ)) - 1 / ((3 : ℕ) + 2) * 2 * T.trace)) ↔ Ric - (1 / 2 * Ric.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = κ • T :=
  einstein_on_perfect (x := fun (v : Fin 4 → ℤ) (i : Fin 3) => ((v i.succ : ℤ) : ℝ)) (r := 2) (by norm_num) (fun (v : Fin 4 → ℤ) hv => by
    have : ∑ i : Fin 3, v i.succ * v i.succ = 2 := (by decide +kernel : ∀ v ∈ RH.ThesisDirac.ways.filter fun v => v 0 = 0, ∑ i : Fin 3, v i.succ * v i.succ = 2) v hv
    rw [dotProduct]; exact_mod_cast this) (fun _ hH z => space_perfect hH z) hR hT κ

end RH.WaysJoins
