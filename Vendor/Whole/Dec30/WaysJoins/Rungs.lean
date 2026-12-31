import Vendor.Whole.Dec30.WaysJoins.CellRules

/-!
# The rungs: a law for every odd norm

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics", "the split is frobius around the circle". "so it doing to be generlizated per rung".

* `star m`: the rung `m`, Hurwitz's quaternions of norm `m` in half units. `four m`: the sites of the square grid at the square distance `m`. `star_holes`: on an odd rung there are only holes. `star_back`: the units exchange the points of a rung.
* **`rungLaw m`**: a cell and the cells that the quaternions of norm `m` lead to, each with the weight 1, and the cell itself with the weight of one class of holes, so that a strain with one number on each class and the sum 0 is left alone. For `m = 1` its points and weights are those of `reggeLaw`.
* `sum_even_class`, `rung_numbers`: the holes of the first class on the rung are twice the sites of `four m`; the weights and inertias of the law.

**Beside it in the tree.** `RH.JitterbugPhase.hecke_is_four_ways`, `ramanujan_is_edge` and `same_shares` have the step at 3 on the waves of spin 4, with the numbers of weight 10; `RH.HurwitzWalk` has the walk at every prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open MvPolynomial Filter Topology Asymptotics
attribute [-instance] Classical.decEq Classical.propDecidable

instance (z : V4) : Decidable (isPoint z) := by unfold isPoint; infer_instance

/-! ## 1. The star of a norm -/

/-- The sites of the square grid at the square distance `m`. -/
def four (m : ℕ) : Finset V4 := (Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m).filter fun a => a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = m

/-- **The rung `m`**: Hurwitz's quaternions of norm `m`, in half units. -/
def star (m : ℕ) : Finset V4 := (Fintype.piFinset fun _ => Finset.Icc (-(2 * m : ℤ)) (2 * m)).filter fun z => isPoint z ∧ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 4 * m

theorem mem_four {m : ℕ} {a : V4} : a ∈ four m ↔ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = m := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, h⟩⟩
  have b : a i ^ 2 ≤ m := by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
  rcases Nat.eq_zero_or_pos m with rfl | p
  · have : a i = 0 := by have : a i ^ 2 = 0 := le_antisymm (by simpa using b) (sq_nonneg _); exact pow_eq_zero_iff two_ne_zero |>.1 this
    simp [this]
  · have : (1 : ℤ) ≤ m := by exact_mod_cast p
    constructor <;> nlinarith

theorem mem_star {m : ℕ} {z : V4} : z ∈ star m ↔ isPoint z ∧ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 4 * m := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, h⟩⟩
  have b : z i ^ 2 ≤ 4 * m := by have := h.2; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  rcases Nat.eq_zero_or_pos m with rfl | p
  · have : z i = 0 := by have : z i ^ 2 = 0 := le_antisymm (by simpa using b) (sq_nonneg _); exact pow_eq_zero_iff two_ne_zero |>.1 this
    simp [this]
  · have : (1 : ℤ) ≤ m := by exact_mod_cast p
    constructor <;> nlinarith

theorem sq_parity (a : ℤ) : a ^ 2 % 2 = a % 2 := by rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [pow_two, Int.mul_emod, h]

/-- On an odd rung there are only holes. -/
theorem star_holes {m : ℕ} (hm : Odd m) {z : V4} (hz : z ∈ star m) : ¬ onSite z := fun h => by
  obtain ⟨-, n⟩ := mem_star.1 hz
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨a0, e0⟩ : ∃ a, z 0 = 2 * a := ⟨z 0 / 2, by omega⟩
  obtain ⟨a1, e1⟩ : ∃ a, z 1 = 2 * a := ⟨z 1 / 2, by omega⟩
  obtain ⟨a2, e2⟩ : ∃ a, z 2 = 2 * a := ⟨z 2 / 2, by omega⟩
  obtain ⟨a3, e3⟩ : ∃ a, z 3 = 2 * a := ⟨z 3 / 2, by omega⟩
  rw [e0, e1, e2, e3] at n h4
  have := sq_parity a0; have := sq_parity a1; have := sq_parity a2; have := sq_parity a3
  have n' : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 2 * k + 1 := by push_cast at n; nlinarith
  omega

/-- The maps of the points keep the distance, and the lattice. -/
theorem back_norm : ∀ g ∈ [backI, backJ, backW, backI', backJ', backW'], ∀ z, isPoint z → isPoint (g z) ∧ g z 0 ^ 2 + g z 1 ^ 2 + g z 2 ^ 2 + g z 3 ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  have half : ∀ {x y z w a b c d : ℤ} (g : V4), g 0 = (a) / 2 → g 1 = b / 2 → g 2 = c / 2 → g 3 = d / 2 → a % 2 = 0 → b % 2 = 0 → c % 2 = 0 → d % 2 = 0 → a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) → g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
    intro x y z w a b c d g g0 g1 g2 g3 ha hb hc hd h
    have a' : a = 2 * g 0 := by omega
    have b' : b = 2 * g 1 := by omega
    have c' : c = 2 * g 2 := by omega
    have d' : d = 2 * g 3 := by omega
    rw [a', b', c', d'] at h; linarith
  intro g hg z hz
  obtain ⟨p1, p2, p3⟩ := hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by simp [backI]; ring⟩; show z 1 % 2 = -z 0 % 2 ∧ -z 0 % 2 = z 3 % 2 ∧ z 3 % 2 = -z 2 % 2; omega
  · refine ⟨?_, by simp [backJ]; ring⟩; show z 2 % 2 = -z 3 % 2 ∧ -z 3 % 2 = -z 0 % 2 ∧ -z 0 % 2 = z 1 % 2; omega
  · refine ⟨?_, half (backW z) rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by ring)⟩
    show ((z 0 + z 1 + z 2 + z 3) / 2) % 2 = ((-z 0 + z 1 + z 2 - z 3) / 2) % 2 ∧ ((-z 0 + z 1 + z 2 - z 3) / 2) % 2 = ((-z 0 - z 1 + z 2 + z 3) / 2) % 2 ∧ ((-z 0 - z 1 + z 2 + z 3) / 2) % 2 = ((-z 0 + z 1 - z 2 + z 3) / 2) % 2
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · refine ⟨?_, by simp [backI']; ring⟩; show z 1 % 2 = -z 0 % 2 ∧ -z 0 % 2 = -z 3 % 2 ∧ -z 3 % 2 = z 2 % 2; omega
  · refine ⟨?_, by simp [backJ']; ring⟩; show z 2 % 2 = z 3 % 2 ∧ z 3 % 2 = -z 0 % 2 ∧ -z 0 % 2 = -z 1 % 2; omega
  · refine ⟨?_, half (backW' z) rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by ring)⟩
    show ((z 0 + z 1 + z 2 + z 3) / 2) % 2 = ((-z 0 + z 1 - z 2 + z 3) / 2) % 2 ∧ ((-z 0 + z 1 - z 2 + z 3) / 2) % 2 = ((-z 0 + z 1 + z 2 - z 3) / 2) % 2 ∧ ((-z 0 + z 1 + z 2 - z 3) / 2) % 2 = ((-z 0 - z 1 + z 2 + z 3) / 2) % 2
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem star_back {m : ℕ} {g : V4 → V4} (hg : g ∈ [backI, backJ, backW, backI', backJ', backW']) {z : V4} (hz : z ∈ star m) : g z ∈ star m := by
  obtain ⟨p, n⟩ := mem_star.1 hz
  obtain ⟨a, b⟩ := back_norm g hg z p
  exact mem_star.2 ⟨a, b.trans n⟩

theorem star_ne {m : ℕ} (hm : 0 < m) {z : V4} (hz : z ∈ star m) : z ≠ 0 := fun h => by
  have n := (mem_star.1 hz).2; rw [h] at n; simp at n; omega

/-- **The law of the rung `m`**: a cell and the cells that the quaternions of norm `m` lead to, each with the weight 1, and the cell itself with the weight of one class of holes, so that a strain with one number on each class and the sum 0 is left alone. For `m = 1` its points and weights are those of `reggeLaw`. -/
def rungLaw (m : ℕ) (hm : Odd m) : Law where
  Z := insert 0 (star m)
  w := fun z => if z = 0 then ((four m).card : ℂ) else 1
  point := fun z hz => by
    rcases Finset.mem_insert.1 hz with rfl | h
    · unfold isPoint; decide
    · exact (mem_star.1 h).1
  kept := fun g hg z hz => by
    rcases Finset.mem_insert.1 hz with rfl | h
    · have : g 0 = 0 := by
        have n := (back_norm g hg 0 (by unfold isPoint; decide)).2
        have q : g 0 0 ^ 2 + g 0 1 ^ 2 + g 0 2 ^ 2 + g 0 3 ^ 2 = 0 := by simpa using n
        funext i; have : g 0 i ^ 2 = 0 := by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1), sq_nonneg (g 0 2), sq_nonneg (g 0 3)]
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [this]; exact ⟨Finset.mem_insert_self _ _, rfl⟩
    · refine ⟨Finset.mem_insert_of_mem (star_back hg h), ?_⟩
      rw [if_neg (star_ne hm.pos h), if_neg (star_ne hm.pos (star_back hg h))]

theorem rung_sum {m : ℕ} (hm : Odd m) (f : V4 → ℂ) (d : Option (Fin 3)) : (rungLaw m hm).sum f d = (if none = d then ((four m).card : ℂ) * f 0 else 0) + ∑ z ∈ star m, if some (kind z) = d then f z else 0 := by
  have z : (0 : V4) ∉ star m := fun h => star_ne hm.pos h rfl
  show ∑ z ∈ insert 0 (star m), _ = _
  rw [Finset.sum_insert z, if_pos (by decide : onSite 0)]; refine congrArg₂ (· + ·) ?_ ?_
  · show (if none = d then (if (0 : V4) = 0 then ((four m).card : ℂ) else 1) * f 0 else 0) = _; rw [if_pos rfl]
  · refine Finset.sum_congr rfl fun y hy => ?_
    show (if (if onSite y then none else some (kind y)) = d then (if y = 0 then ((four m).card : ℂ) else 1) * f y else 0) = _
    rw [if_neg (star_holes hm hy), if_neg (star_ne hm.pos hy), one_mul]

/-- The holes of the first class on the rung are twice the sites of the square grid. -/
theorem sum_even_class {m : ℕ} (f : V4 → ℂ) : (∑ z ∈ star m, if kind z = 0 then f z else 0) = ∑ a ∈ four m, f (a + a) := by
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_nbij' (fun a => a + a) (fun z i => z i / 2) (fun a ha => ?_) (fun z hz => ?_) (fun a _ => ?_) (fun z hz => ?_) (fun a _ => rfl)
  · have n := mem_four.1 ha
    refine Finset.mem_filter.2 ⟨mem_star.2 ⟨?_, ?_⟩, ?_⟩
    · simp only [isPoint, Pi.add_apply]; omega
    · simp only [Pi.add_apply]; linear_combination 4 * n
    · rw [kind, if_pos (by simp only [Pi.add_apply]; omega)]
  · obtain ⟨h, k⟩ := Finset.mem_filter.1 hz
    obtain ⟨p, n⟩ := mem_star.1 h
    have e : z 0 % 2 = 0 := by
      by_contra o; rw [kind, if_neg o] at k; split_ifs at k
      · exact absurd k (by decide)
      · exact absurd k (by decide)
    obtain ⟨p1, p2, p3⟩ := p
    refine mem_four.2 ?_
    obtain ⟨a0, e0⟩ : ∃ a, z 0 = 2 * a := ⟨z 0 / 2, by omega⟩
    obtain ⟨a1, e1⟩ : ∃ a, z 1 = 2 * a := ⟨z 1 / 2, by omega⟩
    obtain ⟨a2, e2⟩ : ∃ a, z 2 = 2 * a := ⟨z 2 / 2, by omega⟩
    obtain ⟨a3, e3⟩ : ∃ a, z 3 = 2 * a := ⟨z 3 / 2, by omega⟩
    rw [e0, e1, e2, e3] at n ⊢
    simp only [Int.mul_ediv_cancel_left _ (two_ne_zero : (2 : ℤ) ≠ 0)]; linarith
  · funext i; simp only [Pi.add_apply]; omega
  · obtain ⟨h, k⟩ := Finset.mem_filter.1 hz
    obtain ⟨⟨p1, p2, p3⟩, n⟩ := mem_star.1 h
    have e : z 0 % 2 = 0 := by
      by_contra o; rw [kind, if_neg o] at k; split_ifs at k
      · exact absurd k (by decide)
      · exact absurd k (by decide)
    funext i; simp only [Pi.add_apply]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem rung_numbers {m : ℕ} (hm : Odd m) : (rungLaw m hm).mass none = (four m).card ∧ (rungLaw m hm).mass (some 0) = (four m).card ∧ (rungLaw m hm).inertia none = 0 ∧ (rungLaw m hm).inertia (some 0) = 4 * m * (four m).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Law.mass, rung_sum]; simp
  · rw [Law.mass, rung_sum]; simp only [reduceCtorEq, if_false, zero_add, Option.some.injEq]; rw [sum_even_class]; simp
  · rw [Law.inertia, rung_sum]; simp
  · rw [Law.inertia, rung_sum]; simp only [reduceCtorEq, if_false, zero_add, Option.some.injEq]
    rw [sum_even_class, Finset.sum_congr rfl fun a ha => ?_, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have n := mem_four.1 ha
    have n' : ((a 0 : ℤ) : ℂ) ^ 2 + (a 1 : ℂ) ^ 2 + (a 2 : ℂ) ^ 2 + (a 3 : ℂ) ^ 2 = m := by exact_mod_cast n
    rw [Fin.sum_univ_four]; simp only [Pi.add_apply]; push_cast; linear_combination 4 * n'

end RH.WaysJoins
