import Vendor.Whole.Dec26.JitterbugPhase.FourFlips
import Vendor.Whole.Dec25.HurwitzWalk.Ramanujan

/-!
# The Hurwitz walk at three is matter on light's rung, and its bound is the rung's edge

Tom, 2026-12-26: "Push and chase", on `HurwitzWalk` at three as matter on light's rung.

`RH.HurwitzWalk` lets each quaternion of norm `p` act on the waves of spin `n/2`; its eigenvalues are the coefficients of the forms of level two. `FourFlips.lean` has the four flips of the cell. They are the same step.

* **`sum_ways`**: the 96 quaternions of norm three are the four ways, each times the 24 units. **`hecke_is_four_ways`**: so on the waves with the cell's symmetry (`heckeOp n 1 v = v`) the Hecke operator at three is the sum of the four ways.
* **`ramanujan_is_edge`**: Ramanujan's bound at three, at spin `n/2`, says exactly that no such wave keeps more than `cos(π/6)` at a step. That is the edge of `Gr(3, 6)` (`rung_edges`), light's own rung.
* **`matter_under_edge`**: at the spins `3`, `4` and `7` it holds with nothing assumed.
* **`same_shares`**: the walk's eigenvalues there, `12`, `−156` and `6252`, are the shares `1/9`, `−13/27` and `521/729` that the shapes on the cell keep (`shape3_keeps`, `shape4_keeps`, `shape7_keeps`).

**What it teaches.** The prime three acts on the cell: its four ways are a step of waves, and the edge of the cell's rung is the bound on that step. The rung's own operator, the handing on along the legs (`hand`), and this one are still two; what they share is the four ways and the number. Light is not one of these waves: the flips do not move its phase at all (`SpaceIsGauge.lean`).

**Triviality check.** `hecke_is_four_ways` is the class number one of Hurwitz's order, written out at three. `ramanujan_is_edge` is `ramanujanAtTwo_iff_walk` with `2√3/4 = cos 30°`; for every spin it is Deligne's theorem at level two, which the tree does not have. `same_shares` compares numbers; that the shapes are the walk's own
waves is known (the forms of degree `n` with even `n` are the shapes of spin `n/2`) and is not proved here.

What is not here: the bound at the other spins; a value for `α`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.JitterbugPhase

open Matrix RH.DLadder.Four RH.HurwitzWalk RH.EichlerLink RH.EichlerHurwitz

/-! ## The walk at three is the four flips -/

theorem nrm_neg (x : ℌ) : nrm (-x) = nrm x := by
  have h : ((nrm (-x) : ℕ) : ℚ) = nrm x := by rw [nrm_cast, nrm_cast, Subring.coe_neg, Quaternion.normSq_neg]
  exact_mod_cast h

/-- A way times a unit. -/
def wayUnit (y : Fin 4 × ℌ) : ℌ := qv (wayV y.1) * y.2

theorem wayUnit_mem {y : Fin 4 × ℌ} (hy : y ∈ (Finset.univ : Finset (Fin 4)) ×ˢ S 1) : wayUnit y ∈ S 3 := by
  rw [mem_S, wayUnit, nrm_mul, way_norm, mem_S.1 (Finset.mem_product.1 hy).2]

theorem wayUnit_inj {y z : Fin 4 × ℌ} (hy : y ∈ (Finset.univ : Finset (Fin 4)) ×ˢ S 1) (h : wayUnit y = wayUnit z) : y = z := by
  have h1 := mem_S.1 (Finset.mem_product.1 hy).2
  rw [wayUnit, wayUnit] at h
  have h2 : hstar y.2 * qv (wayV y.1) = hstar z.2 * qv (wayV z.1) := by
    have := congrArg hstar h
    rwa [hstar_mul, hstar_mul, way_star, way_star, mul_neg, mul_neg, neg_inj] at this
  have hl : y.1 = z.1 := by by_contra hne; exact way_ne hne (by rw [nrm_hstar, h1]) h2
  refine Prod.ext hl ?_
  rw [← hl] at h
  have h4 : nrm (qv (wayV y.1) * (y.2 - z.2)) = 0 := by rw [mul_sub, h, sub_self]; exact nrm_eq_zero.2 rfl
  rw [nrm_mul, way_norm] at h4
  exact sub_eq_zero.1 (nrm_eq_zero.1 (by omega))

theorem wayUnit_surj {x : ℌ} (hx : x ∈ S 3) : ∃ y ∈ (Finset.univ : Finset (Fin 4)) ×ˢ S 1, wayUnit y = x := by
  have h1 : hstar x ∈ S 3 := by rw [mem_S, nrm_hstar]; exact mem_S.1 hx
  obtain ⟨l, ⟨c, hc, h⟩, -⟩ := four_ways h1
  refine ⟨(l, -hstar c), Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [mem_S, nrm_neg, nrm_hstar]; exact mem_S.1 hc
  · have := congrArg hstar h
    rw [hstar_hstar, hstar_mul, way_star] at this
    rw [this, wayUnit]; simp

/-- **The 96 quaternions of norm three are the four ways, each times the 24 units.** -/
theorem sum_ways {M : Type*} [AddCommMonoid M] (f : ℌ → M) : ∑ x ∈ S 3, f x = ∑ l : Fin 4, ∑ c ∈ S 1, f (qv (wayV l) * c) := by
  have e1 : ∑ y ∈ (Finset.univ : Finset (Fin 4)) ×ˢ S 1, f (wayUnit y) = ∑ l : Fin 4, ∑ c ∈ S 1, f (wayUnit (l, c)) := Finset.sum_product _ _ _
  have e2 : ∑ y ∈ (Finset.univ : Finset (Fin 4)) ×ˢ S 1, f (wayUnit y) = ∑ x ∈ S 3, f x :=
    Finset.sum_bij (fun y _ => wayUnit y) (fun _ hy => wayUnit_mem hy) (fun _ hy _ _ h => wayUnit_inj hy h) (fun _ hx => by obtain ⟨y, hy, e⟩ := wayUnit_surj hx; exact ⟨y, hy, e⟩) (fun _ _ => rfl)
  rw [← e2, e1]; rfl

theorem step_mul (n : ℕ) (x y : ℌ) (v : V n) : step n (x * y) v = step n x (step n y v) := by
  rw [step, step, step, ρU_mul, Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

/-- **On waves with the cell's symmetry the Hecke operator at three is the sum of the four ways.** -/
theorem hecke_is_four_ways (n : ℕ) {v : V n} (hv : heckeOp n 1 v = v) : heckeOp n 3 v = ∑ l : Fin 4, step n (qv (wayV l)) v := by
  have h1 : ∑ c ∈ S 1, step n c v = (24 : ℂ) • v := by
    have h := heckeOp_apply n 1 v
    rw [hv] at h
    nth_rewrite 2 [h]
    rw [smul_smul]; norm_num
  rw [heckeOp_apply, sum_ways, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [step_mul]
  rw [← map_sum, h1, map_smul, smul_smul]; norm_num

/-! ## The edge of the rung is the walk's bound -/

/-- **Ramanujan at three is the edge of `Gr(3, 6)`**: it holds at spin `n/2` exactly when no wave with the cell's symmetry keeps more than `cos(π/6)` at a step. -/
theorem ramanujan_is_edge (n : ℕ) : RamanujanAtTwo n 3 ↔ ∀ v : V n, heckeOp n 1 v = v → ‖walk n 3 v‖ ≤ Real.cos (Real.pi / 6) * ‖v‖ := by
  rw [ramanujanAtTwo_iff_walk n Nat.prime_three (by norm_num), Real.cos_pi_div_six]
  have e : 2 * √((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = √3 / 2 := by push_cast; ring
  rw [e]

/-- **With nothing assumed at the spins 3, 4 and 7.** -/
theorem matter_under_edge {n : ℕ} (hn : n = 6 ∨ n = 8 ∨ n = 14) (v : V n) (hv : heckeOp n 1 v = v) : ‖walk n 3 v‖ ≤ Real.cos (Real.pi / 6) * ‖v‖ := by
  rcases hn with rfl | rfl | rfl
  · exact (ramanujan_is_edge 6).1 ramanujanAtTwo_six_three v hv
  · exact (ramanujan_is_edge 8).1 ramanujanAtTwo_eight_three v hv
  · exact (ramanujan_is_edge 14).1 ramanujanAtTwo_fourteen_three v hv

/-- **The shapes keep what the walk's eigenvalues say**: `12`, `−156`, `6252` over `4 · 3^{n/2}` are the shares of `shape3`, `shape4`, `shape7`. -/
theorem same_shares : ((heckeTr 6 3 : ℝ) / 24 / (4 * √3 ^ 6) = 1 / 9 ∧ (heckeTr 8 3 : ℝ) / 24 / (4 * √3 ^ 8) = -13 / 27) ∧ (heckeTr 14 3 : ℝ) / 24 / (4 * √3 ^ 14) = 521 / 729 := by
  have h : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √(3 : ℝ) ^ 6 = 27 := by rw [show 6 = 2 * 3 by norm_num, pow_mul, h]; norm_num
  have h8 : √(3 : ℝ) ^ 8 = 81 := by rw [show 8 = 2 * 4 by norm_num, pow_mul, h]; norm_num
  have h14 : √(3 : ℝ) ^ 14 = 2187 := by rw [show 14 = 2 * 7 by norm_num, pow_mul, h]; norm_num
  rw [heckeTr_six_three, heckeTr_eight_three, heckeTr_fourteen_three, h6, h8, h14]
  norm_num

end RH.JitterbugPhase
