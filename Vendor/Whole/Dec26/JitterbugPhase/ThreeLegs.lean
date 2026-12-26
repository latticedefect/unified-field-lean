import Vendor.Whole.Dec26.JitterbugPhase.RungEdge
import Vendor.Whole.Dec14.Jitterbug.Jitterbug
import Vendor.Nov02.DLadderFour

/-!
# Why `Gr(3, 6)` carries the prime three: its three legs are three of the prime's four neighbours, and the fourth is the axis of triality

Tom, 2026-12-26: "Push and chase", on `Gr(3, 6)`'s prime three from its three legs and triality.

`LightLadder.six_is_three` met `cos 30°` twice, once from the diagram `D₄` of `Gr(3, 6)` and once from Ramanujan's bound at the prime three. Here is the reason, in Hurwitz's quaternions, on the tree's own order `RH.DLadder.Four.ℌ` and its shells `S m`.

**The star.** `D₄` closed by McKay's vertex is a centre with four legs.
* **`closed_star`**: it is `ω = (1 + i + j + k)/2` with the legs `−1, −i, −j, −k` (`d4Aff`). `star_adds_up`: McKay's marks are `2ω = 1 + i + j + k`.
* **`open_star`**: the star seed of `Gr(3, 6)` is `ω` with `−i, −j, −k`. McKay's vertex is `−1`.

**Triality is the turn by the centre**, `x ↦ ω x ω̄`.
* **`turn_star`**: it takes the three legs round by the tree's `ρ4`, as the shift of the six columns does and as Lisi's does. `turn_mckay`: it keeps McKay's vertex.
* **`turn_is_cell`**: on the axes of space it is `RH.Jitterbug.cyc`, the third turn of the cell about `(1, 1, 1)` that `turn_is_triality` is about.

**The prime three.** There are 96 quaternions of norm three, 24 for each of four ways to divide by three (`card_S_prime'`).
* **`four_ways`**: each is a unit times the way `u n ū` of exactly one leg `u = 1, i, j, k`, where `n = i + j + k`. The four ways are the four diagonals of the cube.
* **`turn_ways`**: triality takes the ways round as it takes the legs, by the same `ρ4`. The way it keeps is McKay's (`way_mckay`): the axis `(1, 1, 1)` that it turns about, whose norm is three.

**Why three and no other.**
* `four_only_three`: of the odd primes only three has four ways.
* `edge_star`: a star with `k` legs has the edge `√k`. **`vacuum_only_three`**: so a place with all its `q + 1` neighbours is the vacuum exactly for `q = 3`. **`match_only_three`**: and a place without its way back is at Ramanujan's bound exactly for `q = 3`.

**What it teaches.** `Gr(3, 6)` is one place on the tree of the prime three with its way back left out. The three legs are the ways on, McKay's vertex is the way back, and closing the diagram is putting it in again. The prime is three because the axis of the cell, `(1, 1, 1)`, has norm three.
Triality is what is left of the prime's four ways when one of them is held.

**Triviality check.** Any three things can be taken round by a turn of order three, so `turn_star` and `turn_ways` alone would say little. What they say together is that one map, `u ↦ u n ū`, carries the star's legs to the prime's ways and McKay's vertex to the axis, and that the same turn acts on
both sides. That quaternions of norm `p` fall into `p + 1` classes is Hurwitz's, that `D₄` is his units is well known, and that the group of the four classes at three is the cube's is too. The join is of the legs with the neighbours, as sets with a turn. It is not an identity of
the two operators: the star's products are between roots, and the neighbours are classes of ideals.

What is not here: the same for `E₆` and `E₈`, whose legs are longer; the prime two, where Hurwitz's order ramifies; a value for `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Matrix RH.GrassmannCluster RH.Connect.E8Arithmetic RH.DLadder.Four
open scoped Quaternion

/-! ## Hurwitz's quaternions in their coordinates `m + n i + r j + s ω`, `ω = (1 + i + j + k)/2` -/

/-- The quaternion with the coordinates `v`. -/
def qv (v : V4) : ℌ := ofC v.1 v.2.1 v.2.2.1 v.2.2.2

/-- The product in coordinates (`hq_mul`). -/
def vm (v w : V4) : V4 :=
  (v.1 * w.1 - v.2.1 * w.2.1 - v.2.1 * w.2.2.1 - v.2.1 * w.2.2.2 + v.2.2.1 * w.2.1 - v.2.2.1 * w.2.2.1 - v.2.2.2 * w.2.2.1 - v.2.2.2 * w.2.2.2,
    v.1 * w.2.1 + v.2.1 * w.1 - v.2.1 * w.2.2.1 + v.2.2.1 * w.2.1 + v.2.2.1 * w.2.2.2 + v.2.2.2 * w.2.1 - v.2.2.2 * w.2.2.1,
    v.1 * w.2.2.1 - v.2.1 * w.2.2.1 - v.2.1 * w.2.2.2 + v.2.2.1 * w.1 + v.2.2.1 * w.2.1 + v.2.2.1 * w.2.2.2 + v.2.2.2 * w.2.1,
    v.1 * w.2.2.2 + 2 * v.2.1 * w.2.2.1 + v.2.1 * w.2.2.2 - 2 * v.2.2.1 * w.2.1 - v.2.2.1 * w.2.2.2 + v.2.2.2 * w.1 - v.2.2.2 * w.2.1 + v.2.2.2 * w.2.2.1 + v.2.2.2 * w.2.2.2)

/-- Conjugation in coordinates. -/
def vs (v : V4) : V4 := (v.1 + v.2.2.2, -v.2.1, -v.2.2.1, -v.2.2.2)

theorem qv_mul (v w : V4) : qv v * qv w = qv (vm v w) := Subtype.ext (hq_mul _ _ _ _ _ _ _ _)

theorem qv_star (v : V4) : hstar (qv v) = qv (vs v) := by
  refine Subtype.ext ?_
  rw [hstar_val, qv, qv, ofC_val, ofC_val, vs]
  apply Quaternion.ext <;> simp [hq_re, hq_imI, hq_imJ, hq_imK] <;> ring

theorem qv_add (v w : V4) : qv v + qv w = qv (v.1 + w.1, v.2.1 + w.2.1, v.2.2.1 + w.2.2.1, v.2.2.2 + w.2.2.2) := Subtype.ext (hq_add _ _ _ _ _ _ _ _)

theorem qv_int (z : ℤ) : (z : ℌ) = qv (z, 0, 0, 0) := by
  refine Subtype.ext ?_
  rw [qv, ofC_val]
  apply Quaternion.ext <;> simp [hq_re, hq_imI, hq_imJ, hq_imK]

theorem qv_inj {v w : V4} (h : qv v = qv w) : v = w := by
  have := congrArg crd h
  rwa [qv, qv, crd_ofC, crd_ofC] at this

theorem qv_crd (x : ℌ) : qv (crd x) = x := (eq_ofC x).symm

/-- Twice the inner product, as an integer. -/
def ip (v w : V4) : ℤ := 2 * (v.1 * w.1 + v.2.1 * w.2.1 + v.2.2.1 * w.2.2.1 + v.2.2.2 * w.2.2.2) + (v.1 + v.2.1 + v.2.2.1) * w.2.2.2 + v.2.2.2 * (w.1 + w.2.1 + w.2.2.1)

theorem ip_eq (v w : V4) : qv v * hstar (qv w) + qv w * hstar (qv v) = (ip v w : ℌ) := by
  rw [qv_star, qv_star, qv_mul, qv_mul, qv_add, qv_int]
  congr 1
  simp only [vm, vs, ip, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-! ## The star of the rung, and McKay's vertex -/

/-- The centre `ω = (1 + i + j + k)/2` and the four legs `−1, −i, −j, −k`. -/
def starV : Fin 5 → V4 := ![(0, 0, 0, 1), (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (1, 1, 1, -2)]

/-- **The closed star of `Gr(3, 6)` is Hurwitz's**: `ω` and the four units `−1, −i, −j, −k` have the products of the closed `D₄` diagram. -/
theorem closed_star (i j : Fin 5) : qv (starV i) * hstar (qv (starV j)) + qv (starV j) * hstar (qv (starV i)) = (d4Aff i j : ℌ) := by
  have h : (Matrix.of fun i j => ip (starV i) (starV j)) = d4Aff := by decide
  rw [ip_eq, ← h, of_apply]

/-- **McKay's marks are `2ω = 1 + i + j + k`**: the marks `2, 1, 1, 1, 1` add the star up to nothing. -/
theorem star_adds_up : ∑ i, (d4Marks i : ℌ) * qv (starV i) = 0 := by
  have h0 : (0 : ℌ) = qv (0, 0, 0, 0) := by simpa using qv_int 0
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, qv_int, qv_mul, qv_add, h0]
  congr 1

/-- The star of the rung itself, `ω` and the legs `−i, −j, −k`: McKay's vertex `−1` is left out. -/
def rungV : Fin 4 → V4 := ![(0, 0, 0, 1), (0, -1, 0, 0), (0, 0, -1, 0), (1, 1, 1, -2)]

/-- **The three legs of `Gr(3, 6)` are `−i, −j, −k`**: their products with `ω` are the companion of the star seed (`gr36_star`). -/
theorem open_star (i j : Fin 4) : qv (rungV i) * hstar (qv (rungV j)) + qv (rungV j) * hstar (qv (rungV i)) = (companion Bstar i j : ℌ) := by
  have h : (Matrix.of fun i j => ip (rungV i) (rungV j)) = companion Bstar := by decide
  rw [ip_eq, ← h, of_apply]

/-! ## Triality is the turn by the centre -/

/-- The turn by the centre, `x ↦ ω x ω̄`. -/
def turnQ (x : ℌ) : ℌ := qv (0, 0, 0, 1) * x * hstar (qv (0, 0, 0, 1))

theorem turnQ_qv (v : V4) : turnQ (qv v) = qv (vm (vm (0, 0, 0, 1) v) (vs (0, 0, 0, 1))) := by rw [turnQ, qv_star, qv_mul, qv_mul]

theorem turnQ_mul (x y : ℌ) : turnQ (x * y) = turnQ x * turnQ y := by
  have h : hstar (qv (0, 0, 0, 1)) * qv (0, 0, 0, 1) = 1 := by
    rw [qv_star, qv_mul, show (1 : ℌ) = qv (1, 0, 0, 0) by simpa using qv_int 1]; congr 1
  calc turnQ (x * y) = qv (0, 0, 0, 1) * x * 1 * (y * hstar (qv (0, 0, 0, 1))) := by rw [turnQ]; noncomm_ring
    _ = turnQ x * turnQ y := by rw [← h, turnQ, turnQ]; noncomm_ring

/-- **Triality is the turn by the centre**: it keeps `ω` and takes the legs round by the tree's `ρ4`, as the shift of the six columns does (`starVar_rot2`) and as Lisi's does (`tri_bas1`). -/
theorem turn_star (i : Fin 4) : turnQ (qv (rungV i)) = qv (rungV (ρ4 i)) := by
  rw [turnQ_qv]; congr 1; revert i; decide

/-- And it keeps McKay's vertex. -/
theorem turn_mckay : turnQ (qv (-1, 0, 0, 0)) = qv (-1, 0, 0, 0) := by rw [turnQ_qv]; congr 1

/-- **On the axes of space it is the cell's third turn** about `(1, 1, 1)`, the one that `turn_is_triality` is about. -/
theorem turn_is_cell (v : RH.Jitterbug.V3) :
    (⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ : ℍ[ℝ]) * ⟨0, v 0, v 1, v 2⟩ * star (⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ : ℍ[ℝ]) = ⟨0, (RH.Jitterbug.cyc *ᵥ v) 0, (RH.Jitterbug.cyc *ᵥ v) 1, (RH.Jitterbug.cyc *ᵥ v) 2⟩ := by
  rw [RH.Jitterbug.cyc_mulVec]
  apply Quaternion.ext <;> simp <;> ring

/-! ## The four ways to divide by three -/

/-- The four units `1, i, j, k`: McKay's vertex and the three legs, without their signs. -/
def unitV : Fin 4 → V4 := ![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (-1, -1, -1, 2)]

/-- The way of a leg `u`: the axis `n = i + j + k`, of norm three, turned by `u`, `u n ū`. The four are the four diagonals of the cube. -/
def wayV (l : Fin 4) : V4 := vm (vm (unitV l) (-1, 0, 0, 2)) (vs (unitV l))

theorem way_eq (l : Fin 4) : qv (wayV l) = qv (unitV l) * qv (-1, 0, 0, 2) * hstar (qv (unitV l)) := by rw [qv_star, qv_mul, qv_mul, wayV]

theorem way_norm (l : Fin 4) : nrm (qv (wayV l)) = 3 := by
  have h : ∀ l, hnorm (wayV l).1 (wayV l).2.1 (wayV l).2.2.1 (wayV l).2.2.2 = 3 := by intro l; fin_cases l <;> decide
  have h2 := nrm_crd (qv (wayV l))
  rw [show crd (qv (wayV l)) = wayV l from crd_ofC _ _ _ _, h l] at h2
  exact_mod_cast h2

/-- Two different ways have no common multiple by units. -/
theorem way_ne {a b : Fin 4} (hab : a ≠ b) {c c' : ℌ} (hc : nrm c = 1) (h : c * qv (wayV a) = c' * qv (wayV b)) : False := by
  have h1 : qv (wayV a) * hstar (qv (wayV b)) = ((3 : ℤ) : ℌ) * (hstar c * c') := by
    have e1 : hstar c * c = 1 := by rw [hstar_mul_self, hc]; simp
    have e2 : qv (wayV b) * hstar (qv (wayV b)) = ((3 : ℤ) : ℌ) := by rw [mul_hstar, way_norm]; simp
    calc qv (wayV a) * hstar (qv (wayV b)) = hstar c * (c * qv (wayV a)) * hstar (qv (wayV b)) := by rw [← mul_assoc, e1, one_mul]
      _ = hstar c * c' * (qv (wayV b) * hstar (qv (wayV b))) := by rw [h]; noncomm_ring
      _ = _ := by rw [e2]; exact (Int.cast_commute (3 : ℤ) (hstar c * c')).symm.eq
  rw [← qv_crd (hstar c * c'), qv_int, qv_star, qv_mul, qv_mul] at h1
  have h2 := qv_inj h1
  generalize crd (hstar c * c') = z at h2
  obtain ⟨z0, z1, z2, z3⟩ := z
  have key : ∀ a b : Fin 4, a ≠ b → (vm (wayV a) (vs (wayV b))).1 % 3 ≠ 0 ∨ (vm (wayV a) (vs (wayV b))).2.1 % 3 ≠ 0 ∨ (vm (wayV a) (vs (wayV b))).2.2.1 % 3 ≠ 0 ∨ (vm (wayV a) (vs (wayV b))).2.2.2 % 3 ≠ 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have h3 := key a b hab
  rw [h2] at h3
  simp only [vm] at h3
  omega

/-- **The prime three divides in four ways, one for each leg of the closed star**: every one of the 96 quaternions of norm three is a unit times the way of exactly one leg. -/
theorem four_ways {x : ℌ} (hx : x ∈ S 3) : ∃! l : Fin 4, ∃ c ∈ S 1, x = c * qv (wayV l) := by
  classical
  have hmaps : Set.MapsTo (fun y : ℌ × Fin 4 => y.1 * qv (wayV y.2)) (S 1 ×ˢ (Finset.univ : Finset (Fin 4)) : Finset (ℌ × Fin 4)) (S 3) := fun y hy => by
    have h1 := (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1
    exact Finset.mem_coe.2 (mem_S.2 (by rw [nrm_mul, mem_S.1 h1, way_norm]))
  have hinj : Set.InjOn (fun y : ℌ × Fin 4 => y.1 * qv (wayV y.2)) (S 1 ×ˢ (Finset.univ : Finset (Fin 4)) : Finset (ℌ × Fin 4)) := fun y hy z hz h => by
    have h1 := mem_S.1 (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1
    have hl : y.2 = z.2 := by by_contra hne; exact way_ne hne h1 h
    refine Prod.ext ?_ hl
    have h2 : y.1 * qv (wayV y.2) = z.1 * qv (wayV y.2) := by
      have h' : y.1 * qv (wayV y.2) = z.1 * qv (wayV z.2) := h
      rwa [← hl] at h'
    have h3 : qv (wayV y.2) ≠ 0 := fun h0 => by have := way_norm y.2; rw [h0, nrm_eq_zero.2 rfl] at this; omega
    have h4 := congrArg (fun w => w * hstar (qv (wayV y.2))) h2
    simp only [mul_assoc, mul_hstar, way_norm] at h4
    have h5 : ((3 : ℕ) : ℌ) * y.1 = ((3 : ℕ) : ℌ) * z.1 := by rw [(Nat.cast_commute 3 y.1).eq, (Nat.cast_commute 3 z.1).eq]; exact h4
    have h6 : nrm (y.1 - z.1) = 0 := by
      have : ((3 : ℕ) : ℌ) * (y.1 - z.1) = 0 := by rw [mul_sub, h5, sub_self]
      have := congrArg nrm this
      rw [nrm_mul, nrm_natCast, nrm_eq_zero.2 rfl] at this; omega
    exact sub_eq_zero.1 (nrm_eq_zero.1 h6)
  have hcard : (S 3).card ≤ (S 1 ×ˢ (Finset.univ : Finset (Fin 4))).card := by
    rw [Finset.card_product, card_S_prime' Nat.prime_three (by norm_num), card_S_one, Finset.card_univ, Fintype.card_fin]
  obtain ⟨y, hy, e⟩ := Finset.surjOn_of_injOn_of_card_le _ hmaps hinj hcard (Finset.mem_coe.2 hx)
  have h1 := (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1
  refine ⟨y.2, ⟨y.1, h1, e.symm⟩, fun l ⟨c, hc, h⟩ => ?_⟩
  by_contra hne
  exact way_ne hne (mem_S.1 hc) (h.symm.trans e.symm)

/-- The way of McKay's vertex is the axis `i + j + k` itself. -/
theorem way_mckay : wayV 0 = (-1, 0, 0, 2) := by decide

/-- **Triality on the four ways**: the turn by the centre keeps the way of McKay's vertex, the axis it turns about, and takes the ways of the three legs round, by the same `ρ4`. -/
theorem turn_ways (l : Fin 4) : turnQ (qv (wayV l)) = qv (wayV (ρ4 l)) := by
  rw [turnQ_qv]; congr 1; revert l; decide

/-! ## Why three -/

/-- **Of the odd primes only three has as many ways as the closed star has legs**: `p + 1 = 4`. -/
theorem four_only_three {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (S p).card = (S 1).card * 4 ↔ p = 3 := by
  rw [card_S_prime' hp hp2, card_S_one]; omega

/-- The star with `k` legs. -/
def starC (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j => if i = j then 2 else if i = 0 ∨ j = 0 then -1 else 0

/-- **A star with `k` legs has the edge `√k`.** -/
theorem edge_star {k : ℕ} (hk : 0 < k) : Edge (starC k) √k := by
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hss : √(k : ℝ) * √k = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
  have ent : ∀ i j, (2 - starC k) i j = if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 0 := fun i j => by
    rw [Matrix.sub_apply, starC, of_apply]
    by_cases h : i = j
    · simp [h, ofNat_apply]
    · by_cases h2 : i = 0 ∨ j = 0 <;> simp [h, h2, ofNat_apply]
  refine edge_of_pos (v := Fin.cons √k fun _ => 1) ?_ ?_ (fun i => ?_) ?_
  · ext i j; simp only [transpose_apply, starC, of_apply, eq_comm (a := j) (b := i), or_comm (a := j = 0)]
  · ext i j; rw [map_apply, ent]; split_ifs <;> simp_all
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hs
    · simp
  · funext i
    simp only [mulVec, dotProduct, hand, map_apply, ent, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, hss]
    · simp [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- The star of the rung and the closed star are the ones with three and with four legs. -/
theorem stars_are : starC 3 = companion Bstar ∧ starC 4 = d4Aff := ⟨by decide, by decide⟩

/-- **The place of a prime `q` on its own tree is the vacuum exactly at three**: with all its `q + 1` neighbours its edge is `2` only for `q = 3`. -/
theorem vacuum_only_three {q : ℝ} (hq : 0 < q) : √(q + 1) = 2 ↔ q = 3 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by linarith) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- **And only at three is a place without its way back at Ramanujan's bound**: `√q/√(q + 1) = 2√q/(q + 1)` exactly for `q = 3`. -/
theorem match_only_three {q : ℝ} (hq : 0 < q) : √q / √(q + 1) = 2 * √q / (q + 1) ↔ q = 3 := by
  have h0 : 0 < √q := Real.sqrt_pos.2 hq
  have h1 : 0 < √(q + 1) := Real.sqrt_pos.2 (by linarith)
  have h2 : √(q + 1) * √(q + 1) = q + 1 := Real.mul_self_sqrt (by linarith)
  rw [← vacuum_only_three hq, div_eq_div_iff h1.ne' (by linarith)]
  constructor
  · intro h
    have h3 : √q * √(q + 1) * (√(q + 1) - 2) = 0 := by linear_combination h + √q * h2
    have := (mul_eq_zero.1 h3).resolve_left (mul_pos h0 h1).ne'
    linarith
  · intro h; linear_combination √q * √(q + 1) * h - √q * h2

end RH.JitterbugPhase
