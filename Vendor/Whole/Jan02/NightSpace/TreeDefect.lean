import Vendor.Whole.Nov17.YmGapNewer.PrimeTrees
import Vendor.Whole.Dec14.TreeTrapping.TreeTrapping
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A defect on the tree of a prime, for every wave and not only the round ones

**In plain words.** On the tree where each place has `q + 1` neighbours put a defect of strength `V` at one place. `RH.TreeTrapping` says when it holds a wave, for waves that depend only on the distance from the defect; that no other wave can be held was cited there and not proved. Here it is proved. Any wave on the tree whose squares add up, held above `2√q`, is the round one: it falls by one and the same factor with each step away from the defect.

* `Held y V E`: a wave `u ≠ 0` on all places with `Σ u² < ∞` and `adj u + V δ_y u = E u`.
* **`held_is_round`**: if `E > 2√q`, then `u x = u y · ρ^(steps from y)`, with `V = 1/ρ − ρ`, `E = 1/ρ + qρ` and `qρ² < 1`.
* **`whole_tree`**: there is a held wave above `2√q` exactly when `V > (q − 1)/√q`, which is `2 sinh η`, `η` the rapidity of `q`. **`same_as_radial`**: so exactly when there is a round one in `RH.TreeTrapping`.
* **`energy`**: its level is the one of `RH.TreeTrapping.bound_state_energy`, `2√q cosh (arsinh (V/2) − η)`. `one_level`: there is no other.
* **`no_free_wave`**: without a defect no wave whose squares add up has a level above `2√q`.
* **`line`**: for `q = 1`, the line, the weakest defect holds a wave.

**The idea.** The tree has its exact answer to a push at any place, the kernel of `YangMills.GoldenTree.greens_function`: it falls by `ρ` with each step. Paired with it, the equation of a held wave gives the value of the wave at every place at once.

**What it teaches.** On a tree a defect sees only distance. Nothing about the waves that are not round had to be looked at one by one.

**What was there**, used by name: `greens_function`, `resolvent`, `adj`, `dist`; `threshold_eq`, `energy_eq_exp`, `bound_state_iff`. The same law for a crystal is `RH.NightSpace.DefectLevel.least`; the proof there is another one, since a crystal has no such closed answer.

**What it is not.** Levels at or below `2√q`, and below `−2√q`, are not treated. The places of the tree are words, as in `GoldenTree`, and `dist` is the distance defined there.

**Triviality check.** The one thing that had to be made is `adj_swap`: for waves whose squares add up the sum over neighbours can be read from either side. Classical (Kesten; Cartier).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.TreeDefect

open Finset YangMills.GoldenTree RH.TreeTrapping RH.BoostRotation

variable {q : ℕ}

local notation "apart" => YangMills.GoldenTree.dist

/-- **A wave held by the defect** of strength `V` at the place `y`, at the level `E`. -/
def Held (y : Vertex q) (V E : ℝ) : Prop :=
  ∃ u : Vertex q → ℝ, u ≠ 0 ∧ (Summable fun x => u x ^ 2) ∧ ∀ x, adj u x + (if x = y then V * u y else 0) = E * u x

/-! ## The sum over neighbours from either side -/

/-- Each place is one of the two roots or a child. -/
def place : Bool ⊕ (Vertex q × Fin q) → Vertex q
  | .inl s => (s, [])
  | .inr p => child p.1 p.2

theorem child_pair_injective : Function.Injective fun p : Vertex q × Fin q => child p.1 p.2 := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  have h' : child x a = child y b := h
  have e : x = y := by rw [← parent_child x a, h', parent_child]
  subst e
  exact Prod.ext rfl (child_injective x h')

theorem place_bijective : Function.Bijective (place (q := q)) := by
  constructor
  · rintro (s | p) (t | r) h
    · have h' : ((s, []) : Vertex q) = (t, []) := h
      exact congrArg Sum.inl (Prod.ext_iff.1 h').1
    · have h' : ((s, []) : Vertex q) = child r.1 r.2 := h
      have := (Prod.ext_iff.1 h').2
      simp [child] at this
    · have h' : child p.1 p.2 = ((t, []) : Vertex q) := h
      have := (Prod.ext_iff.1 h').2
      simp [child] at this
    · exact congrArg Sum.inr (child_pair_injective h)
  · rintro ⟨s, v⟩
    rcases List.eq_nil_or_concat v with rfl | ⟨w, a, rfl⟩
    · exact ⟨.inl s, rfl⟩
    · exact ⟨.inr ((s, w), a), by simp [place, child]⟩

theorem parent_sum {F : Vertex q → Vertex q → ℝ} {c : ℝ} (h : HasSum (fun p : Vertex q × Fin q => F p.1 (child p.1 p.2)) c) :
    HasSum (fun x => F (parent x) x) (F (false, []) (true, []) + F (true, []) (false, []) + c) := by
  refine (Equiv.ofBijective place place_bijective).hasSum_iff.1 (HasSum.sum ?_ ?_)
  · have k := hasSum_fintype fun s : Bool => F (!s, []) (s, [])
    rw [Fintype.sum_bool] at k
    exact k
  · refine h.congr_fun fun p => ?_
    show F (parent (child p.1 p.2)) (child p.1 p.2) = _
    rw [parent_child]

theorem child_sum {F : Vertex q → Vertex q → ℝ} {c : ℝ} (h : HasSum (fun p : Vertex q × Fin q => F p.1 (child p.1 p.2)) c) :
    HasSum (fun x => ∑ a : Fin q, F x (child x a)) c := h.prod_fiberwise fun _ => hasSum_fintype _

theorem pair_square {f : Vertex q → ℝ} (hf : Summable fun x => f x ^ 2) :
    (Summable fun p : Vertex q × Fin q => f p.1 ^ 2) ∧ Summable fun p : Vertex q × Fin q => f (child p.1 p.2) ^ 2 := by
  constructor
  · have f0 : (0 : Vertex q × Fin q → ℝ) ≤ fun p => f p.1 ^ 2 := fun p => sq_nonneg _
    refine (summable_prod_of_nonneg f0).2 ⟨fun x => (hasSum_fintype _).summable, (hf.mul_left (q : ℝ)).congr fun x => ?_⟩
    rw [tsum_fintype]; simp
  · exact hf.comp_injective child_pair_injective

theorem product_sum {X : Type*} {u v : X → ℝ} (hu : Summable fun x => u x ^ 2) (hv : Summable fun x => v x ^ 2) : Summable fun x => u x * v x := by
  refine Summable.of_norm_bounded (hu.add hv) fun x => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (u x + v x), sq_nonneg (u x - v x), sq_nonneg (u x), sq_nonneg (v x)]

/-- **The sum over neighbours can be read from either side.** -/
theorem adj_swap {f g : Vertex q → ℝ} (hf : Summable fun x => f x ^ 2) (hg : Summable fun x => g x ^ 2) :
    ∃ c, HasSum (fun x => adj f x * g x) c ∧ HasSum (fun x => adj g x * f x) c := by
  have a := (product_sum (pair_square hf).1 (pair_square hg).2).hasSum
  have b := (product_sum (pair_square hg).1 (pair_square hf).2).hasSum
  have a1 := parent_sum (F := fun x y => f x * g y) a
  have a2 := child_sum (F := fun x y => f x * g y) a
  have b1 := parent_sum (F := fun x y => g x * f y) b
  have b2 := child_sum (F := fun x y => g x * f y) b
  refine ⟨_, (a1.add b2).congr_fun fun x => ?_, ?_⟩
  · rw [adj, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · have k := b1.add a2
    have e : ∀ A B : ℝ, g (false, []) * f (true, []) + g (true, []) * f (false, []) + B + A = f (false, []) * g (true, []) + f (true, []) * g (false, []) + A + B := fun A B => by ring
    rw [e] at k
    refine k.congr_fun fun x => ?_
    rw [adj, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ## The round wave -/

theorem length_le (v w : List (Fin q)) : v.length ≤ wdist v w + w.length := by
  induction v generalizing w with
  | nil => simp
  | cons a v ih =>
    cases w with
    | nil => simp
    | cons b w =>
      by_cases h : a = b
      · subst h; have := ih w; simp; omega
      · simp only [wdist_cons_cons, if_neg h, List.length_cons]; omega

theorem depth_le (x y : Vertex q) : x.2.length ≤ apart x y + y.2.length := by
  by_cases h : x.1 = y.1
  · rw [YangMills.GoldenTree.dist, if_pos h]; exact length_le _ _
  · rw [YangMills.GoldenTree.dist, if_neg h]; omega

theorem words_sum {r : ℝ} (r0 : 0 ≤ r) (hr : q * r < 1) : Summable fun x : Vertex q => r ^ x.2.length := by
  have L : Summable fun l : List (Fin q) => r ^ l.length := by
    refine List.equivSigmaTuple.symm.summable_iff.1 ?_
    have f0 : ∀ p : Σ n, Fin n → Fin q, 0 ≤ r ^ p.1 := fun p => pow_nonneg r0 _
    have k : Summable fun p : Σ n, Fin n → Fin q => r ^ p.1 := by
      refine (summable_sigma_of_nonneg f0).2 ⟨fun n => (hasSum_fintype _).summable, ?_⟩
      refine (summable_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg q) r0) hr).congr fun n => ?_
      rw [tsum_fintype]; simp [mul_pow]
    refine k.congr fun p => ?_
    simp [List.equivSigmaTuple]
  have f0 : (0 : Vertex q → ℝ) ≤ fun x => r ^ x.2.length := fun x => pow_nonneg r0 _
  exact (summable_prod_of_nonneg f0).2 ⟨fun _ => L, (hasSum_fintype _).summable⟩

/-- The squares of the round wave add up. -/
theorem round_square {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (h2 : q * ρ ^ 2 < 1) (C : ℝ) (y : Vertex q) : Summable fun x => kernel C ρ x y ^ 2 := by
  refine ((words_sum (sq_nonneg ρ) h2).mul_left (C ^ 2 / (ρ ^ y.2.length) ^ 2)).of_nonneg_of_le (fun x => sq_nonneg _) fun x => ?_
  have a : ρ ^ (apart x y + y.2.length) ≤ ρ ^ x.2.length := pow_le_pow_of_le_one h0.le h1.le (depth_le x y)
  rw [pow_add] at a
  have p : 0 < ρ ^ y.2.length := pow_pos h0 _
  have b : ρ ^ apart x y ≤ ρ ^ x.2.length / ρ ^ y.2.length := (le_div_iff₀ p).2 a
  have c : (ρ ^ apart x y) ^ 2 ≤ (ρ ^ x.2.length / ρ ^ y.2.length) ^ 2 := pow_le_pow_left₀ (pow_pos h0 _).le b 2
  calc kernel C ρ x y ^ 2 = C ^ 2 * (ρ ^ apart x y) ^ 2 := by rw [kernel, mul_pow]
    _ ≤ C ^ 2 * (ρ ^ x.2.length / ρ ^ y.2.length) ^ 2 := mul_le_mul_of_nonneg_left c (sq_nonneg C)
    _ = C ^ 2 / (ρ ^ y.2.length) ^ 2 * (ρ ^ 2) ^ x.2.length := by rw [div_pow, ← pow_mul, ← pow_mul, mul_comm x.2.length 2]; ring

/-- A level above `2√q` belongs to one rate of falling. -/
theorem exists_rate (hq : 1 ≤ q) {E : ℝ} (hE : 2 * √(q : ℝ) < E) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ q * ρ ^ 2 < 1 ∧ E = ρ⁻¹ + q * ρ := by
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) < q := by linarith
  have hs := Real.sq_sqrt q0.le
  have s0 := Real.sqrt_nonneg (q : ℝ)
  have E0 : 0 < E := by linarith
  have big : 4 * (q : ℝ) < E ^ 2 := by nlinarith
  have D2 := Real.sq_sqrt (sub_pos.2 big).le
  have D0 := Real.sqrt_pos.2 (sub_pos.2 big)
  generalize √(E ^ 2 - 4 * (q : ℝ)) = D at D2 D0
  have DE : D < E := by nlinarith
  have r0 : 0 < (E - D) / (2 * q) := div_pos (by linarith) (by linarith)
  have key : q * ((E - D) / (2 * q)) ^ 2 = E * ((E - D) / (2 * q)) - 1 := by field_simp; linear_combination D2
  have two : E * ((E - D) / (2 * q)) < 2 := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  generalize (E - D) / (2 * q) = ρ at r0 key two
  have sm : q * ρ ^ 2 < 1 := by linarith
  refine ⟨ρ, r0, by nlinarith, sm, ?_⟩
  field_simp; linarith

/-- **Every held wave above `2√q` is round.** -/
theorem held_is_round (hq : 1 ≤ q) {y : Vertex q} {V E : ℝ} (hE : 2 * √(q : ℝ) < E) {u : Vertex q → ℝ} (hu : u ≠ 0) (hs : Summable fun x => u x ^ 2)
    (eq : ∀ x, adj u x + (if x = y then V * u y else 0) = E * u x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ q * ρ ^ 2 < 1 ∧ E = ρ⁻¹ + q * ρ ∧ V = ρ⁻¹ - ρ ∧ u y ≠ 0 ∧ ∀ x, u x = u y * ρ ^ apart x y := by
  obtain ⟨ρ, r0, r1, r2, rE⟩ := exists_rate hq hE
  have val : ∀ z, u z = V * u y * kernel (ρ / (1 - ρ ^ 2)) ρ y z := fun z => by
    have hK := round_square r0 r1 r2 (ρ / (1 - ρ ^ 2)) z
    obtain ⟨c, c1, c2⟩ := adj_swap hs hK
    have m := (product_sum hs hK).hasSum.mul_left E
    have a : HasSum (fun x => if x = y then V * u y * kernel (ρ / (1 - ρ ^ 2)) ρ y z else 0) (V * u y * kernel (ρ / (1 - ρ ^ 2)) ρ y z) := hasSum_ite_eq y _
    have b : HasSum (fun x => if x = z then u z else 0) (u z) := hasSum_ite_eq z _
    have a' := a.unique ((m.sub c1).congr_fun fun x => by
      have := eq x
      split_ifs at this ⊢ with h
      · subst h; linear_combination kernel (ρ / (1 - ρ ^ 2)) ρ x z * this
      · linear_combination kernel (ρ / (1 - ρ ^ 2)) ρ x z * this)
    have b' := b.unique ((m.sub c2).congr_fun fun x => by
      have g := greens_function (q := q) r0 r1 x z
      rw [← rE] at g
      split_ifs at g ⊢ with h
      · subst h; linear_combination -u x * g
      · linear_combination -u x * g)
    rw [a', b']
  have y0 : u y ≠ 0 := fun z => hu (funext fun x => by rw [val x, z]; simp)
  have d : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have VC : V * (ρ / (1 - ρ ^ 2)) = 1 := by
    have h := val y
    rw [kernel, dist_self, pow_zero, mul_one] at h
    exact mul_left_cancel₀ y0 (by linear_combination -h)
  refine ⟨ρ, r0, r1, r2, rE, ?_, y0, fun x => ?_⟩
  · field_simp at VC ⊢; linear_combination VC
  · rw [val x, kernel, dist_comm y x]; linear_combination u y * ρ ^ apart x y * VC

/-- **The round wave is held.** -/
theorem round_is_held (y : Vertex q) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) (r2 : q * ρ ^ 2 < 1) : Held y (ρ⁻¹ - ρ) (ρ⁻¹ + q * ρ) := by
  have one : kernel 1 ρ y y = 1 := by rw [kernel, dist_self, pow_zero, mul_one]
  refine ⟨fun x => kernel 1 ρ x y, fun z => ?_, round_square r0 r1 r2 1 y, fun x => ?_⟩
  · have := congrFun z y
    rw [one] at this; exact one_ne_zero this
  · have g := resolvent (q := q) 1 r0.ne' x y
    show adj (fun z => kernel 1 ρ z y) x + (if x = y then (ρ⁻¹ - ρ) * kernel 1 ρ y y else 0) = (ρ⁻¹ + q * ρ) * kernel 1 ρ x y
    rw [one]
    split_ifs at g ⊢ <;> linear_combination -g

theorem rate_level (hq : 1 ≤ q) {ρ : ℝ} (r0 : 0 < ρ) (r2 : q * ρ ^ 2 < 1) : 2 * √(q : ℝ) < ρ⁻¹ + q * ρ ∧ ((q : ℝ) - 1) / √(q : ℝ) < ρ⁻¹ - ρ := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hs := Real.sq_sqrt q0.le
  have s0 := Real.sqrt_pos.2 q0
  generalize √(q : ℝ) = s at hs s0 ⊢
  rw [← hs] at r2 ⊢
  have sr : s * ρ < 1 := by nlinarith [mul_pos s0 r0]
  constructor
  · have e : ρ⁻¹ + s ^ 2 * ρ - 2 * s = (1 - s * ρ) ^ 2 / ρ := by field_simp; ring
    have : 0 < (1 - s * ρ) ^ 2 / ρ := div_pos (pow_pos (by linarith) 2) r0
    linarith
  · have e : ρ⁻¹ - ρ - (s ^ 2 - 1) / s = (1 - s * ρ) * (s + ρ) / (s * ρ) := by field_simp; ring
    have : 0 < (1 - s * ρ) * (s + ρ) / (s * ρ) := div_pos (mul_pos (by linarith) (by linarith)) (mul_pos s0 r0)
    linarith

/-- **The defect on the whole tree.** -/
theorem whole_tree (hq : 1 ≤ q) (y : Vertex q) (V : ℝ) :
    ((∃ E, 2 * √(q : ℝ) < E ∧ Held y V E) ↔ ((q : ℝ) - 1) / √(q : ℝ) < V) ∧ ((∃ E, 2 * √(q : ℝ) < E ∧ Held y V E) ↔ 2 * Real.sinh (rapidity q) < V) := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have main : (∃ E, 2 * √(q : ℝ) < E ∧ Held y V E) ↔ ((q : ℝ) - 1) / √(q : ℝ) < V := by
    constructor
    · rintro ⟨E, hE, u, hu, hs, eq⟩
      obtain ⟨ρ, r0, -, r2, -, rV, -⟩ := held_is_round hq hE hu hs eq
      rw [rV]; exact (rate_level hq r0 r2).2
    · intro hV
      rw [← threshold_eq q0] at hV
      have lt : rapidity (q : ℝ) < Real.arsinh (V / 2) := by
        rw [← Real.arsinh_sinh (rapidity (q : ℝ)), Real.arsinh_lt_arsinh]; linarith
      have big : √(q : ℝ) < Real.exp (Real.arsinh (V / 2)) := by rw [← exp_rapidity q0]; exact Real.exp_lt_exp.2 lt
      have s1 : 1 ≤ √(q : ℝ) := Real.one_le_sqrt.2 q1
      have sh : 2 * Real.sinh (Real.arsinh (V / 2)) = V := by rw [Real.sinh_arsinh]; ring
      rw [Real.sinh_eq, Real.exp_neg] at sh
      have t0 := Real.exp_pos (Real.arsinh (V / 2))
      generalize Real.exp (Real.arsinh (V / 2)) = t at big sh t0
      have hs := Real.sq_sqrt q0.le
      have r1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have r2 : q * t⁻¹ ^ 2 < 1 := by
        rw [inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity), ← hs]; exact pow_lt_pow_left₀ big (Real.sqrt_nonneg _) two_ne_zero
      refine ⟨_, (rate_level hq (inv_pos.2 t0) r2).1, ?_⟩
      have h := round_is_held y (inv_pos.2 t0) r1 r2
      have e : t⁻¹⁻¹ - t⁻¹ = V := by rw [inv_inv]; linarith
      rwa [e] at h
  exact ⟨main, by rw [main, threshold_eq q0]⟩

/-- **The round waves of `RH.TreeTrapping` are the whole story**, above `2√q`. -/
theorem same_as_radial (hq : 1 ≤ q) (y : Vertex q) (V : ℝ) : (∃ E, 2 * √(q : ℝ) < E ∧ Held y V E) ↔ ∃ E ψ, 2 * √(q : ℝ) < E ∧ IsBoundState q V E ψ := by
  rw [(whole_tree hq y V).2, bound_state_iff (by exact_mod_cast (by omega : 0 < q))]

/-- **The level is the one of `RH.TreeTrapping.bound_state_energy`.** -/
theorem energy (hq : 1 ≤ q) {y : Vertex q} {V E : ℝ} (hE : 2 * √(q : ℝ) < E) (h : Held y V E) : E = 2 * √(q : ℝ) * Real.cosh (Real.arsinh (V / 2) - rapidity q) := by
  obtain ⟨u, hu, hs, eq⟩ := h
  obtain ⟨ρ, r0, -, -, rE, rV, -⟩ := held_is_round hq hE hu hs eq
  have a : Real.arsinh (V / 2) = -Real.log ρ := by
    have : V / 2 = Real.sinh (-Real.log ρ) := by rw [Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log r0, rV]
    rw [this, Real.arsinh_sinh]
  rw [energy_eq_exp (by exact_mod_cast (by omega : 0 < q)), a, neg_neg, Real.exp_neg, Real.exp_log r0, rE]

/-- One defect, one level. -/
theorem one_level (hq : 1 ≤ q) {y : Vertex q} {V E F : ℝ} (hE : 2 * √(q : ℝ) < E) (hF : 2 * √(q : ℝ) < F) (h : Held y V E) (k : Held y V F) : E = F := by
  rw [energy hq hE h, energy hq hF k]

/-- **Without a defect there is no such wave above `2√q`.** -/
theorem no_free_wave (hq : 1 ≤ q) {E : ℝ} (hE : 2 * √(q : ℝ) < E) {u : Vertex q → ℝ} (hs : Summable fun x => u x ^ 2) (eq : ∀ x, adj u x = E * u x) : u = 0 := by
  by_contra hu
  have h : Held ((true, []) : Vertex q) 0 E := ⟨u, hu, hs, fun x => by rw [eq x]; simp⟩
  have := ((whole_tree hq _ 0).1).1 ⟨E, hE, h⟩
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have : 0 ≤ ((q : ℝ) - 1) / √(q : ℝ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

/-- **On the line**, `q = 1`, the weakest defect holds a wave. -/
theorem line (y : Vertex 1) (V : ℝ) : (∃ E, 2 < E ∧ Held y V E) ↔ 0 < V := by
  have h := (whole_tree le_rfl y V).1
  simpa using h

end RH.NightSpace.TreeDefect

#print axioms RH.NightSpace.TreeDefect.adj_swap
#print axioms RH.NightSpace.TreeDefect.held_is_round
#print axioms RH.NightSpace.TreeDefect.round_is_held
#print axioms RH.NightSpace.TreeDefect.whole_tree
#print axioms RH.NightSpace.TreeDefect.same_as_radial
#print axioms RH.NightSpace.TreeDefect.energy
#print axioms RH.NightSpace.TreeDefect.one_level
#print axioms RH.NightSpace.TreeDefect.no_free_wave
#print axioms RH.NightSpace.TreeDefect.line
