import Vendor.Whole.Dec26.JitterbugPhase.ThreeLegs
import Vendor.Whole.Dec26.QUE.HeckeTree

/-!
# The prime three on light's rung: four flips of the cell, with no relation between them

Tom, 2026-12-26: "Push and chase", on `HurwitzWalk` at three as matter on light's rung.

`ThreeLegs.lean` found the four ways to divide by three: one for each leg of `Gr(3, 6)` and one for McKay's vertex. Here is what they do.

**A step is a flip.** `way_is_diag`: the way of a leg has no real part, it is a diagonal of the cube. **`way_is_flip`**: so on space it is the half turn about that diagonal. `flip_flip`, `flip_diag`, `flip_dot`.

**Matter is shapes on the cell** (`Keeps`): a function of the directions of space keeps the share `c` when its mean over the four flips is `c` times itself.
* `photon_keeps`: what does not depend on the direction keeps all of itself.
* **`shape3_keeps`** `xyz` keeps `1/9`; **`shape4_keeps`** `−13/27`; **`shape6_keeps`** `−17/27` and `shape6'_keeps` `103/243`; **`shape7_keeps`** `521/729`. The signs say that a flip turns the shape over more than it keeps it. All are under `cos(π/6) = 0.866`, the edge of `Gr(3, 6)`.

**The flips have no relation.**
* **`way_aba`**: `aba = 2a + 3b` for two different ways.
* **`ways_free`**: so no word of flips without a repeat is divisible by three, and **`flips_free`**: none brings space back. Going on flipping without undoing the last flip, the cell never comes back to where it was.
* The words are the tree with four neighbours at each place of `RH.QUE.words`: the tree of the prime three.

**Matter on the tree.** **`shape_on_tree`**: read along the flips, a shape that keeps `c` is an eigenfunction of that tree with the value `4c` (`RH.QUE.IsEigen`). `matter_spreads`: so it does not stay on the cell; the balls of the tree around it hold a mass that grows with their radius (`ball_spread`).

**What it teaches.** The tree of the prime three is the cell flipping about its four diagonals. That the bound for matter is `cos 30°` and not `1` is because the flips never close up: a wave that is handed on along them has more and more places to be in.

**Triviality check.** The shapes are polynomial identities, by `ring`; that they are all the shapes of spin up to `7` with the tetrahedron's symmetry was found in Sage and is not proved here, nor that they are harmonic. That norm-three quaternions generate a free product is of the kind of Lubotzky, Phillips and
Sarnak; the proof by `aba = 2a + 3b` is short. `flips_free` is said of quaternions, `y ↦ x y x̄`; with `way_is_flip` that is the turn of space. Why no relation gives exactly `cos 30°` (Kesten) is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Matrix RH.DLadder.Four RH.QUE
open scoped Quaternion

/-! ## The four ways are the four flips of the cell -/

/-- The four diagonals of the cube. -/
def diagZ : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- **The flip**: the half turn about the diagonal `l`. -/
def flip (l : Fin 4) (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => 2 / 3 * (diagZ l 0 * v 0 + diagZ l 1 * v 1 + diagZ l 2 * v 2) * diagZ l i - v i

/-- **The way of a leg is its diagonal**, with no real part. -/
theorem way_is_diag (l : Fin 4) : (qv (wayV l) : ℍ[ℚ]) = ⟨0, diagZ l 0, diagZ l 1, diagZ l 2⟩ := by
  fin_cases l <;> apply Quaternion.ext <;> simp [qv, wayV, vm, vs, unitV, diagZ, hq_re, hq_imI, hq_imJ, hq_imK] <;> norm_num

/-- **And what it does to space is the flip about it**, three times over. -/
theorem way_is_flip (l : Fin 4) (v : Fin 3 → ℝ) :
    (⟨0, diagZ l 0, diagZ l 1, diagZ l 2⟩ : ℍ[ℝ]) * ⟨0, v 0, v 1, v 2⟩ * star (⟨0, diagZ l 0, diagZ l 1, diagZ l 2⟩ : ℍ[ℝ]) = ⟨0, 3 * flip l v 0, 3 * flip l v 1, 3 * flip l v 2⟩ := by
  fin_cases l <;> apply Quaternion.ext <;> simp [flip, diagZ] <;> ring

/-- Turned round, a way is its opposite. -/
theorem way_star (l : Fin 4) : hstar (qv (wayV l)) = -qv (wayV l) := by
  have : -qv (wayV l) = ((-1 : ℤ) : ℌ) * qv (wayV l) := by push_cast; rw [neg_one_mul]
  rw [this, qv_star, qv_int, qv_mul]
  congr 1; clear this; revert l; decide

theorem flip_flip (l : Fin 4) (v : Fin 3 → ℝ) : flip l (flip l v) = v := by
  funext i; fin_cases l <;> fin_cases i <;> simp [flip, diagZ] <;> ring

/-- A flip keeps its own diagonal. -/
theorem flip_diag (l : Fin 4) : flip l (fun i => diagZ l i) = fun i => (diagZ l i : ℝ) := by
  funext i; fin_cases l <;> fin_cases i <;> simp [flip, diagZ] <;> norm_num

theorem flip_dot (l : Fin 4) (v w : Fin 3 → ℝ) : flip l v ⬝ᵥ flip l w = v ⬝ᵥ w := by
  fin_cases l <;> simp [flip, diagZ, dotProduct, Fin.sum_univ_succ] <;> ring

/-! ## Matter on the cell: shapes, and what they keep -/

/-- A shape `f` on the directions of space keeps the share `c` when its mean over the four flips is `c` times itself. -/
def Keeps (f : (Fin 3 → ℝ) → ℝ) (c : ℝ) : Prop := ∀ v, (∑ l, f (flip l v)) / 4 = c * f v

/-- What does not depend on the direction keeps all: the photon. -/
theorem photon_keeps : Keeps (fun _ => 1) 1 := fun v => by simp

/-- Spin 3: `xyz`. -/
def shape3 (v : Fin 3 → ℝ) : ℝ := v 0 * v 1 * v 2
/-- Spin 4: the cubic harmonic. -/
def shape4 (v : Fin 3 → ℝ) : ℝ := v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 - 3 * (v 0 ^ 2 * v 1 ^ 2 + v 1 ^ 2 * v 2 ^ 2 + v 2 ^ 2 * v 0 ^ 2)
/-- Spin 6, the one that changes sign under a quarter turn. -/
def shape6 (v : Fin 3 → ℝ) : ℝ := (v 0 ^ 2 - v 1 ^ 2) * (v 1 ^ 2 - v 2 ^ 2) * (v 2 ^ 2 - v 0 ^ 2)
/-- Spin 6, the cubic one. -/
def shape6' (v : Fin 3 → ℝ) : ℝ := 2 * (v 0 ^ 6 + v 1 ^ 6 + v 2 ^ 6) - 15 * (v 0 ^ 4 * v 1 ^ 2 + v 0 ^ 2 * v 1 ^ 4 + v 1 ^ 4 * v 2 ^ 2 + v 1 ^ 2 * v 2 ^ 4 + v 2 ^ 4 * v 0 ^ 2 + v 2 ^ 2 * v 0 ^ 4) + 180 * (v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2)
/-- Spin 7. -/
def shape7 (v : Fin 3 → ℝ) : ℝ := v 0 * v 1 * v 2 * (3 * (v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4) - 5 * (v 0 ^ 2 * v 1 ^ 2 + v 1 ^ 2 * v 2 ^ 2 + v 2 ^ 2 * v 0 ^ 2))

theorem shape3_keeps : Keeps shape3 (1 / 9) := fun v => by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, shape3, flip, diagZ]
  simp; ring

theorem shape4_keeps : Keeps shape4 (-13 / 27) := fun v => by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, shape4, flip, diagZ]
  simp; ring

theorem shape6_keeps : Keeps shape6 (-17 / 27) := fun v => by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, shape6, flip, diagZ]
  simp; ring

theorem shape6'_keeps : Keeps shape6' (103 / 243) := fun v => by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, shape6', flip, diagZ]
  simp; ring

theorem shape7_keeps : Keeps shape7 (521 / 729) := fun v => by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, shape7, flip, diagZ]
  simp; ring

/-! ## The flips have no relation: the tree of the prime three -/

/-- `aba = 2a + 3b` for two different ways. -/
theorem way_aba {a b : Fin 4} (h : a ≠ b) : qv (wayV a) * qv (wayV b) * qv (wayV a) = ((2 : ℤ) : ℌ) * qv (wayV a) + ((3 : ℤ) : ℌ) * qv (wayV b) := by
  rw [qv_int, qv_int, qv_mul, qv_mul, qv_mul, qv_mul, qv_add]
  congr 1
  revert h; fin_cases a <;> fin_cases b <;> decide

/-- The product of the ways along a word. -/
def along (w : List (Fin 4)) : ℌ := (w.map fun a => qv (wayV a)).prod

theorem along_snoc (w : List (Fin 4)) (a : Fin 4) : along (w ++ [a]) = along w * qv (wayV a) := by simp [along]

theorem along_norm (w : List (Fin 4)) : nrm (along w) = 3 ^ w.length := by
  induction w with
  | nil => simp [along, nrm_one]
  | cons a w ih => rw [along, List.map_cons, List.prod_cons, nrm_mul, way_norm, List.length_cons, pow_succ, mul_comm, ← ih]; rfl

theorem words_succ {k : ℕ} {w : List (Fin 4)} (h : w ∈ words 4 (k + 1)) : ∃ u ∈ words 4 k, ∃ a, u.getLast? ≠ some a ∧ w = u ++ [a] := by
  simp only [words, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨u, hu, a, ha, e⟩ := h
  exact ⟨u, hu, a, ha, e.symm⟩

/-- **No word of flips without a repeat is divisible by three.** -/
theorem ways_free : ∀ k : ℕ, ∀ w ∈ words 4 (k + 1), ¬∃ z : ℌ, along w = ((3 : ℤ) : ℌ) * z := by
  intro k
  induction k with
  | zero =>
    rintro w hw ⟨z, hz⟩
    obtain ⟨u, hu, a, -, rfl⟩ := words_succ hw
    have : u = [] := by simpa [words] using hu
    subst this
    rw [along_snoc, show along [] = 1 by simp [along], one_mul, ← qv_crd z, qv_int, qv_mul] at hz
    have h := qv_inj hz
    generalize crd z = y at h
    obtain ⟨y0, y1, y2, y3⟩ := y
    have key : ∀ a : Fin 4, (wayV a).2.2.2 % 3 ≠ 0 := by intro a; fin_cases a <;> decide
    have h2 := key a
    rw [h] at h2
    simp only [vm] at h2
    omega
  | succ k ih =>
    rintro w hw ⟨z, hz⟩
    obtain ⟨u, hu, a, ha, rfl⟩ := words_succ hw
    obtain ⟨t, -, b, -, rfl⟩ := words_succ hu
    have hab : b ≠ a := fun h => ha (by simp [h])
    refine ih _ hu ⟨along (t ++ [b]) - (z * qv (wayV b) - along t * qv (wayV a)), ?_⟩
    rw [along_snoc] at hz
    have h1 : along t * (qv (wayV b) * qv (wayV a) * qv (wayV b)) = ((3 : ℤ) : ℌ) * (z * qv (wayV b)) := by
      calc _ = along (t ++ [b]) * qv (wayV a) * qv (wayV b) := by rw [along_snoc]; noncomm_ring
        _ = _ := by rw [hz, mul_assoc]
    rw [way_aba hab, along_snoc] at *
    generalize along t = T at *
    generalize qv (wayV b) = B at *
    generalize qv (wayV a) = A at *
    generalize z * B = Z at *
    push_cast at *
    have e2 : ∀ x : ℌ, 2 * x = x + x := fun x => two_mul x
    have e3 : ∀ x : ℌ, 3 * x = x + x + x := fun x => by rw [show (3 : ℌ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    rw [e2, e3, e3, mul_add, mul_add, mul_add, mul_add] at h1
    rw [e3]
    generalize T * B = X at *
    generalize T * A = Y at *
    have h2 : X = X + X + X + (Y + Y + Y) - (X + X + (Y + Y + Y)) := by abel
    rw [h1] at h2
    calc X = X + X + X + (Y + Y + Y) - (Z + Z + Z) := h2
      _ = _ := by abel

/-- **So no word of flips without a repeat brings space back**: it moves some quaternion. The four flips have no relation but that each undoes itself. -/
theorem flips_free {k : ℕ} {w : List (Fin 4)} (hw : w ∈ words 4 (k + 1)) : ¬∀ y : ℌ, along w * y * hstar (along w) = ((3 ^ (k + 1) : ℕ) : ℌ) * y := by
  intro h
  have hn := along_norm w
  rw [length_of_mem_words hw] at hn
  have h0 : hstar (along w) * along w = ((3 ^ (k + 1) : ℕ) : ℌ) := by rw [hstar_mul_self, hn]
  have hc : ∀ y : ℌ, along w * y = y * along w := fun y => by
    have h1 : ((3 ^ (k + 1) : ℕ) : ℌ) * (along w * y) = ((3 ^ (k + 1) : ℕ) : ℌ) * (y * along w) := by
      calc _ = along w * y * ((3 ^ (k + 1) : ℕ) : ℌ) := (Nat.cast_commute (3 ^ (k + 1)) (along w * y)).eq
        _ = along w * y * (hstar (along w) * along w) := by rw [h0]
        _ = _ := by rw [← mul_assoc, h y, mul_assoc]
    have h2 : nrm (along w * y - y * along w) = 0 := by
      have h3 : ((3 ^ (k + 1) : ℕ) : ℌ) * (along w * y - y * along w) = 0 := by rw [mul_sub, h1, sub_self]
      have h4 := congrArg nrm h3
      rw [nrm_mul, nrm_natCast, nrm_eq_zero.2 rfl] at h4
      have : 0 < 3 ^ (k + 1) * 3 ^ (k + 1) := by positivity
      exact (Nat.mul_eq_zero.1 h4).resolve_left this.ne'
    exact sub_eq_zero.1 (nrm_eq_zero.1 h2)
  have e1 := hc (qv (0, 1, 0, 0))
  have e2 := hc (qv (0, 0, 1, 0))
  have hr := along_norm w
  have hf := ways_free k w hw
  rw [← qv_crd (along w)] at e1 e2 hf
  rw [length_of_mem_words hw] at hr
  have hr2 := nrm_crd (along w)
  generalize crd (along w) = p at e1 e2 hf hr2
  obtain ⟨m, n, r, s⟩ := p
  rw [qv_mul, qv_mul] at e1 e2
  have e1 := qv_inj e1
  have e2 := qv_inj e2
  simp only [vm, Prod.mk.injEq] at e1 e2
  obtain ⟨hs, hn0, hr0⟩ : s = 0 ∧ n = 0 ∧ r = 0 := by refine ⟨?_, ?_, ?_⟩ <;> omega
  subst hs hn0 hr0
  rw [hr] at hr2
  simp only [hnorm] at hr2
  have h3 : (3 : ℤ) ∣ m ^ 2 := ⟨3 ^ k, by push_cast at hr2; rw [pow_succ] at hr2; linarith⟩
  obtain ⟨j, rfl⟩ := (Int.prime_three).dvd_of_dvd_pow h3
  exact hf ⟨qv (j, 0, 0, 0), by rw [qv_int, qv_mul]; congr 1; simp [vm]⟩

/-! ## Matter spreads over the tree -/

/-- Where a direction is after the flips of a word. -/
def place (v : Fin 3 → ℝ) (w : List (Fin 4)) : Fin 3 → ℝ := w.foldl (fun x a => flip a x) v

theorem place_snoc (v : Fin 3 → ℝ) (w : List (Fin 4)) (a : Fin 4) : place v (w ++ [a]) = flip a (place v w) := by simp [place]

/-- **A shape that keeps `c` is a wave on the tree of the prime three** with the value `4c`: read it along the flips, and at every word its four neighbours add up to `4c` times itself. -/
theorem shape_on_tree {f : (Fin 3 → ℝ) → ℝ} {c : ℝ} (h : Keeps f c) (v : Fin 3 → ℝ) : IsEigen (fun w => f (place v w)) (4 * c) := by
  intro k w _
  have h1 : 4 * c * f (place v w) = ∑ l, f (flip l (place v w)) := by have := h (place v w); linarith
  simp only [place_snoc, h1]
  rcases w.eq_nil_or_concat with rfl | ⟨u, b, rfl⟩
  · simp [nexts]
  · rw [List.concat_eq_append]
    have e : nexts (u ++ [b]) = Finset.univ.erase b := by ext a; simp [nexts, eq_comm]
    rw [if_neg (by simp), List.dropLast_concat, e, place_snoc, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), flip_flip]

/-- **Matter does not stay on the cell**: the balls of the tree around it hold a mass that grows with their radius, by the tree's `ball_spread`. -/
theorem matter_spreads {f : (Fin 3 → ℝ) → ℝ} {c : ℝ} (h : Keeps f c) (v : Fin 3 → ℝ) (j : ℕ) :
    (j : ℝ) * ((((4 : ℕ) : ℝ) - 1) / ((4 : ℕ) : ℝ) * ((((4 : ℕ) : ℝ) ^ 2 - (4 * c) ^ 2) / ((((4 : ℕ) : ℝ) - 1) ^ 2 * (1 + |4 * c| / (2 * √(((4 : ℕ) : ℝ) - 1))))) * f v ^ 2) ≤
      ∑ k ∈ Finset.range (2 * j + 1), ∑ w ∈ words 4 k, f (place v w) ^ 2 :=
  ball_spread (shape_on_tree h v) (by norm_num) j

end RH.JitterbugPhase
