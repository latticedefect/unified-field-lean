import Vendor.Whole.Dec14.FreyCollapse.FreyCollapse
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.HalfPlane
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Cone

/-!
# The closed universe's whole row of bounces is Euclid's algorithm, and each bounce is a sign

Tom, 2026-12-31: "Chase the bounces: Try the closed universe's whole row of bounces, not just one", "this is deep chase".

Between two bounces the closed universe is in a Kasner epoch: its three sides have a velocity `v` that is null for the DeWitt form.

* **`null_root`**: a null velocity has a root: three numbers `s₀ + s₁ + s₂ = 0` with `vᵢ = −sⱼ sₖ` (`vel`). Their squares are the sums of two velocities (`root_sq`). So an epoch is a sum `P + Q = −R`.
* **`flip_is_sign`**: the bounce at the wall `i` reverses the sign of one of the two numbers of that wall, keeps the other, and the third is what makes the sum zero again: `(P, Q, −(P + Q)) ↦ (P, −Q, −(P − Q))`.
  `one_growing`: in every epoch with no `sᵢ = 0` exactly one of the three walls grows. `parity_kept`: a flip changes no number of the root by an odd multiple, so an epoch of whole numbers keeps its even one for ever.
* **`whole_row`**, `word_root`: a closed universe near the singularity is one root for ever: every later epoch is a matrix of whole numbers, `1` modulo `2`, applied to it.
* **`cone_bounce_root`**: the billiards that vacuum Bianchi IX tends to at the singularity (`RH.GravityLaw.BianchiNine.Flow.coneBilliard`) do this at each of their bounces.

In order, `P ≥ Q ≥ 0`, the row is `euc`: take the smaller number from the larger.
* **`euc_is_flip`**, `euc_bkl`: this is the bounce, with the axes renamed, and on `u = P/Q` it is the map of Belinski, Khalatnikov and Lifshitz.
* **`square_cut`**: each flip lowers the rate `2PQ` by `2Q²`: it cuts the largest square off the rectangle `P × Q`. **`squares_fill`**: the squares of the whole row fill the rectangle, `∑ Qₙ² = P₀ Q₀`, for every universe. `rate_tendsto`: the flips slow down
  to nothing. `rates_fall`: each is strictly slower than the one before, so the row is not the motion of one top, which repeats (`half_period`, `HalfPeriod.lean`).
* **`row_ends_iff`**: the row ends exactly when `P₀/Q₀` is a fraction, and then `ends_at_schwarzschild`: the last epoch has `P = Q`, the Schwarzschild epoch, whose curve is `y² = x³ − x`, of rank `0` (`Row.lean`).
* **`golden_row`**: the row whose flips are all alike is the golden one, `P = φ Q`, and it is the only one; there each flip is slower than the last by `φ²`.
* **`flip_frobenius`**: for whole numbers the epoch's curve is the Frey curve of `Q + P`. A flip keeps the primes of its two numbers. At a prime of `Q` Frobenius's sign stays; at a prime of `P` it is multiplied by `(−1/p)`: it is reversed exactly
  when `p ≡ 3 (mod 4)`. The root is fixed up to a common sign; here the flip keeps `P` and reverses `Q`. With `Q` kept and `P` reversed the two kinds of prime change places.

**What it teaches.** The wall of the billiard is a square root away from a sign. The spin `−w` turned to `+w` and the number `Q` turned to `−Q` are the same act. What passes from one flip to the next is the pair `(P, Q)`, and the row does with it what Euclid did.

**Triviality check.** That a null vector in three dimensions is the square of a real spinor is classical, and so are the map `u ↦ u − 1`, its continued fraction (`RH.GravityLaw.GaussErgodic.era_eq`, `RH.CollatzTable.convergent_era`) and the squares in a rectangle.
What is new in the tree: the bounce as a sign, the growth rates of the row and their sum, and the join to the top and to Frobenius. `squares_fill` uses no continued fraction.

**Not here.** The exact solution between two bounces, which follows the row only in the limit at the singularity; how long it stays in each epoch.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open Filter Topology Real
open RH.GravityLaw.BianchiNine (curvWall ConeBilliard)
open RH.GravityLaw.DeWittWave (dewitt)
open RH.WallLattice (reflect3)

/-! ## 1. The root of an epoch, and the bounce as a sign -/

section Root

variable {R : Type*} [CommRing R]

/-- The velocity whose root is `s`. -/
def vel (s : Fin 3 → R) (i : Fin 3) : R := -(s (i + 1) * s (i + 2))

/-- The flip at the wall `i`: of the wall's two numbers one stays, one is reversed, and the third makes the sum zero. -/
def flipAt (i : Fin 3) (s : Fin 3 → R) (j : Fin 3) : R := if j = i then s (i + 2) - s (i + 1) else if j = i + 1 then s (i + 1) else -s (i + 2)

theorem flip_sum (i : Fin 3) (s : Fin 3 → R) : ∑ j, flipAt i s j = 0 := by
  fin_cases i <;> simp [flipAt, Fin.sum_univ_three] <;> ring

/-- Two flips at one wall undo each other. -/
theorem flip_flip (i : Fin 3) {s : Fin 3 → R} (h : ∑ j, s j = 0) : flipAt i (flipAt i s) = s := by
  rw [Fin.sum_univ_three] at h
  funext j
  fin_cases i <;> fin_cases j <;> simp [flipAt] <;> linear_combination -h

/-- **A flip changes each number of the root by an even multiple.** -/
theorem parity_kept (i : Fin 3) {s : Fin 3 → R} (h : ∑ j, s j = 0) (j : Fin 3) : ∃ m, flipAt i s j = s j + 2 * m := by
  rw [Fin.sum_univ_three] at h
  refine ⟨if j = i then s (i + 2) else if j = i + 1 then 0 else -s (i + 2), ?_⟩
  fin_cases i <;> fin_cases j <;> simp [flipAt] <;> first | ring1 | linear_combination -h

end Root

theorem reflect_curv (i : Fin 3) (v : Fin 3 → ℝ) (j : Fin 3) : reflect3 (curvWall i) v j = if j = i then -v i else v j + 2 * v i :=
  congrFun (RH.GravityLaw.BianchiNine.reflect_curvWall i v) j

/-- **The bounce is a sign.** -/
theorem flip_is_sign (i : Fin 3) {s : Fin 3 → ℝ} (h : ∑ j, s j = 0) : reflect3 (curvWall i) (vel s) = vel (flipAt i s) := by
  rw [Fin.sum_univ_three] at h
  funext j
  rw [reflect_curv]
  fin_cases i <;> fin_cases j <;> simp [vel, flipAt]
  · linear_combination (-s 2) * h
  · linear_combination (-s 1) * h
  · linear_combination (-s 2) * h
  · linear_combination (-s 0) * h
  · linear_combination (-s 1) * h
  · linear_combination (-s 0) * h

/-- The squares of the root are the sums of two velocities. -/
theorem root_sq {s : Fin 3 → ℝ} (h : ∑ j, s j = 0) (i : Fin 3) : s i ^ 2 = vel s (i + 1) + vel s (i + 2) := by
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> simp [vel]
  · linear_combination (s 0) * h
  · linear_combination (s 1) * h
  · linear_combination (s 2) * h

theorem vel_null {s : Fin 3 → ℝ} (h : ∑ j, s j = 0) : dewitt (vel s) = 0 := by
  rw [Fin.sum_univ_three] at h
  simp [dewitt, vel, Fin.sum_univ_three]
  linear_combination (-2 * (s 0 * s 1 * s 2)) * h

/-- **Every null velocity of a growing volume has a root.** -/
theorem null_root {v : Fin 3 → ℝ} (hv : dewitt v = 0) (hpos : 0 < ∑ i, v i) : ∃ s : Fin 3 → ℝ, ∑ j, s j = 0 ∧ vel s = v := by
  have h0 : v 0 * v 1 + v 1 * v 2 + v 2 * v 0 = 0 := by simp only [dewitt, Fin.sum_univ_three] at hv; linarith
  rw [Fin.sum_univ_three] at hpos
  have e1 : (v 0 + v 1) * (v 0 + v 2) = v 0 ^ 2 := by linear_combination h0
  have e2 : (v 0 + v 1) * (v 1 + v 2) = v 1 ^ 2 := by linear_combination h0
  have e3 : (v 0 + v 2) * (v 1 + v 2) = v 2 ^ 2 := by linear_combination h0
  have a : 0 ≤ v 0 + v 1 := by
    by_contra hn
    have hn := not_le.1 hn
    have h2 : v 0 + v 2 ≤ 0 := by by_contra hc; nlinarith [mul_neg_of_neg_of_pos hn (not_le.1 hc), sq_nonneg (v 0)]
    have h3 : v 1 + v 2 ≤ 0 := by by_contra hc; nlinarith [mul_neg_of_neg_of_pos hn (not_le.1 hc), sq_nonneg (v 1)]
    linarith
  have b : 0 ≤ v 0 + v 2 := by
    by_contra hn
    have hn := not_le.1 hn
    have h2 : v 0 + v 1 ≤ 0 := by by_contra hc; nlinarith [mul_neg_of_neg_of_pos hn (not_le.1 hc), sq_nonneg (v 0)]
    have h3 : v 1 + v 2 ≤ 0 := by by_contra hc; nlinarith [mul_neg_of_neg_of_pos hn (not_le.1 hc), sq_nonneg (v 2)]
    linarith
  have key : ∃ P Q : ℝ, P ^ 2 = v 0 + v 2 ∧ Q ^ 2 = v 0 + v 1 ∧ P * Q = -v 0 := by
    have hm : √(v 0 + v 2) * √(v 0 + v 1) = |v 0| := by rw [← Real.sqrt_mul b, mul_comm, e1, Real.sqrt_sq_eq_abs]
    rcases le_total (v 0) 0 with h | h
    · exact ⟨_, _, Real.sq_sqrt b, Real.sq_sqrt a, by rw [hm, abs_of_nonpos h]⟩
    · exact ⟨-√(v 0 + v 2), _, by rw [neg_sq, Real.sq_sqrt b], Real.sq_sqrt a, by rw [neg_mul, hm, abs_of_nonneg h]⟩
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := key
  refine ⟨![-(P + Q), P, Q], by simp [Fin.sum_univ_three], ?_⟩
  funext i
  fin_cases i <;> simp [vel]
  · linear_combination -hPQ
  · linear_combination hQ + hPQ
  · linear_combination hP + hPQ

/-- **In every epoch exactly one wall grows.** -/
theorem one_growing {s : Fin 3 → ℝ} (h : ∑ j, s j = 0) (h0 : ∀ j, s j ≠ 0) : ∃! i, vel s i < 0 := by
  rw [Fin.sum_univ_three] at h
  have p : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → (-(x * y) < 0 ↔ (0 < x ∧ 0 < y ∨ x < 0 ∧ y < 0)) := fun hx hy => by rw [neg_lt_zero, mul_pos_iff]
  have e0 : vel s 0 < 0 ↔ (0 < s 1 ∧ 0 < s 2 ∨ s 1 < 0 ∧ s 2 < 0) := p (h0 1) (h0 2)
  have e1 : vel s 1 < 0 ↔ (0 < s 2 ∧ 0 < s 0 ∨ s 2 < 0 ∧ s 0 < 0) := p (h0 2) (h0 0)
  have e2 : vel s 2 < 0 ↔ (0 < s 0 ∧ 0 < s 1 ∨ s 0 < 0 ∧ s 1 < 0) := p (h0 0) (h0 1)
  have fin : ∀ {P : Fin 3 → Prop}, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := fun {P} => by rw [Fin.forall_fin_succ, Fin.forall_fin_two]; rfl
  rcases lt_or_gt_of_ne (h0 0) with a | a <;> rcases lt_or_gt_of_ne (h0 1) with b | b <;> rcases lt_or_gt_of_ne (h0 2) with c | c
  · linarith
  · refine ⟨2, e2.2 (Or.inr ⟨a, b⟩), fin.2 ⟨fun k => ?_, fun k => ?_, fun _ => rfl⟩⟩
    · rcases e0.1 k with k | k <;> linarith [k.1, k.2]
    · rcases e1.1 k with k | k <;> linarith [k.1, k.2]
  · refine ⟨1, e1.2 (Or.inr ⟨c, a⟩), fin.2 ⟨fun k => ?_, fun _ => rfl, fun k => ?_⟩⟩
    · rcases e0.1 k with k | k <;> linarith [k.1, k.2]
    · rcases e2.1 k with k | k <;> linarith [k.1, k.2]
  · refine ⟨0, e0.2 (Or.inl ⟨b, c⟩), fin.2 ⟨fun _ => rfl, fun k => ?_, fun k => ?_⟩⟩
    · rcases e1.1 k with k | k <;> linarith [k.1, k.2]
    · rcases e2.1 k with k | k <;> linarith [k.1, k.2]
  · refine ⟨0, e0.2 (Or.inr ⟨b, c⟩), fin.2 ⟨fun _ => rfl, fun k => ?_, fun k => ?_⟩⟩
    · rcases e1.1 k with k | k <;> linarith [k.1, k.2]
    · rcases e2.1 k with k | k <;> linarith [k.1, k.2]
  · refine ⟨1, e1.2 (Or.inl ⟨c, a⟩), fin.2 ⟨fun k => ?_, fun _ => rfl, fun k => ?_⟩⟩
    · rcases e0.1 k with k | k <;> linarith [k.1, k.2]
    · rcases e2.1 k with k | k <;> linarith [k.1, k.2]
  · refine ⟨2, e2.2 (Or.inl ⟨a, b⟩), fin.2 ⟨fun k => ?_, fun k => ?_, fun _ => rfl⟩⟩
    · rcases e0.1 k with k | k <;> linarith [k.1, k.2]
    · rcases e1.1 k with k | k <;> linarith [k.1, k.2]
  · linarith

/-! ## 2. The whole path -/

/-- The flip at the wall `i` as a matrix of whole numbers. -/
def flipMat (i j k : Fin 3) : ℤ := if j = i then (if k = i then 1 else if k = i + 2 then 2 else 0) else if j = i + 1 then (if k = i + 1 then 1 else 0) else if k = i + 2 then -1 else 0

/-- What a matrix of whole numbers does to a root. -/
def act (M : Matrix (Fin 3) (Fin 3) ℤ) (s : Fin 3 → ℝ) (j : Fin 3) : ℝ := ∑ k, (M j k : ℝ) * s k

theorem flip_act (i : Fin 3) {s : Fin 3 → ℝ} (h : ∑ j, s j = 0) : flipAt i s = act (Matrix.of (flipMat i)) s := by
  rw [Fin.sum_univ_three] at h
  funext j
  fin_cases i <;> fin_cases j <;> simp [flipAt, act, flipMat, Fin.sum_univ_three] <;> linear_combination -h

theorem flip_level (i : Fin 3) : ∃ N : Matrix (Fin 3) (Fin 3) ℤ, Matrix.of (flipMat i) = 1 + (2 : ℤ) • N := by
  refine ⟨Matrix.of fun j k => (flipMat i j k - (1 : Matrix (Fin 3) (Fin 3) ℤ) j k) / 2, ?_⟩
  revert i; decide

theorem act_mul (M N : Matrix (Fin 3) (Fin 3) ℤ) (s : Fin 3 → ℝ) : act (M * N) s = act M (act N s) := by
  funext j
  simp only [act, Matrix.mul_apply, Fin.sum_univ_three]
  push_cast; ring

/-- **Any sequence of bounces is one matrix of whole numbers on the root**, and it is `1` modulo `2`. -/
theorem word_root {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {g : Equiv.Perm UpperHalfPlane} (h : RH.GravityLaw.BianchiNine.WallWord F g) :
    ∃ M N : Matrix (Fin 3) (Fin 3) ℤ, M = 1 + (2 : ℤ) • N ∧ ∀ s : Fin 3 → ℝ, ∑ j, s j = 0 → ∑ j, act M s j = 0 ∧ F (vel s) = vel (act M s) := by
  induction h with
  | one =>
    refine ⟨1, 0, by simp, fun s hs => ?_⟩
    have e : act 1 s = s := by funext j; fin_cases j <;> simp [act, Matrix.one_apply]
    rw [e]; exact ⟨hs, rfl⟩
  | step i _ ih =>
    obtain ⟨M, N, hM, k⟩ := ih
    obtain ⟨N', hN'⟩ := flip_level i
    refine ⟨Matrix.of (flipMat i) * M, N' + N + (2 : ℤ) • (N' * N), ?_, fun s hs => ?_⟩
    · rw [hN', hM]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      abel
    · obtain ⟨k1, k2⟩ := k s hs
      rw [act_mul, ← flip_act i k1]
      exact ⟨flip_sum i _, by rw [Function.comp_apply, k2, flip_is_sign i k1]⟩

/-- **The whole row of a closed universe is one root.** From a time inside the cone on, a limit of vacuum Bianchi IX is one null line, with a root `s`, folded by bounces; at every later time the folded direction has for root a matrix of whole numbers,
`1` modulo `2`, applied to `s`. -/
theorem whole_row {X : Fin 3 → ℝ → ℝ} (hX : ConeBilliard X) {l₁ : ℝ} (hl₁ : 0 < l₁) (hin : dewitt (fun i => X i l₁) < 0) :
    ∃ s : Fin 3 → ℝ, ∑ j, s j = 0 ∧ 0 < ∑ i, vel s i ∧ ∀ l, l₁ ≤ l → ∃ (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (g : Equiv.Perm UpperHalfPlane) (r : ℝ) (M N : Matrix (Fin 3) (Fin 3) ℤ),
      RH.GravityLaw.BianchiNine.WallWord F g ∧ 0 ≤ r ∧ (fun i => X i l) = F (fun i => X i l₁ + vel s i * r) ∧ M = 1 + (2 : ℤ) • N ∧ ∑ j, act M s j = 0 ∧ F (vel s) = vel (act M s) := by
  obtain ⟨v, hv, hpos, h⟩ := hX.unfold hl₁ hin
  obtain ⟨s, hs, rfl⟩ := null_root hv hpos
  refine ⟨s, hs, hpos, fun l hl => ?_⟩
  obtain ⟨F, g, r, hw, hr, he⟩ := h l hl
  obtain ⟨M, N, hM, k⟩ := word_root hw
  exact ⟨F, g, r, M, N, hw, hr, he, hM, k s hs⟩

/-- **The billiards of the closed universe do this at every bounce.** At a time when a limit of vacuum Bianchi IX meets one wall, the velocity before has a root `s`, and the velocity after is that of the flipped root, in volume time. -/
theorem cone_bounce_root {X : Fin 3 → ℝ → ℝ} (hX : ConeBilliard X) {l₀ : ℝ} (hl : 0 < l₀) {i : Fin 3} (h0 : X i l₀ = 0) (hj : ∀ j, j ≠ i → 0 < X j l₀) :
    ∃ ε > 0, ∃ s : Fin 3 → ℝ, ∑ j, s j = 0 ∧ vel s i ≤ 0 ∧ (∀ l ∈ Set.Icc (l₀ - ε) l₀, ∀ j, X j l = X j l₀ + vel s j * (l - l₀)) ∧
      ∀ l ∈ Set.Icc l₀ (l₀ + ε), ∀ j, X j l = X j l₀ + vel (flipAt i s) j / (∑ k, vel (flipAt i s) k) * (l - l₀) := by
  obtain ⟨ε, hε, v, hv, h1, h2, h3, h4, h5⟩ := hX.bounce l₀ hl i h0 hj
  obtain ⟨s, hs, rfl⟩ := null_root hv (by rw [h1]; exact one_pos)
  refine ⟨ε, hε, s, hs, h2, h4, fun l hl j => ?_⟩
  have e : ∑ k, vel (flipAt i s) k = 1 + 2 * vel s i := by
    rw [← flip_is_sign i hs, ← h1]
    simp only [reflect_curv, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  rw [h5 l hl j, e, flip_is_sign i hs]

/-! ## 3. The whole row, in order: Euclid's algorithm -/

/-- The root of an epoch in order. -/
def root (P Q : ℝ) : Fin 3 → ℝ := ![-(P + Q), P, Q]

theorem root_sum (P Q : ℝ) : ∑ j, root P Q j = 0 := by simp [root, Fin.sum_univ_three]

/-- One step of the row: take the smaller number from the larger, and put the two in order. -/
def euc (s : ℝ × ℝ) : ℝ × ℝ := if 2 * s.2 ≤ s.1 then (s.1 - s.2, s.2) else (s.2, s.1 - s.2)

/-- Half the growth rate of the flip: the area of the rectangle `P × Q`. -/
def area (s : ℝ × ℝ) : ℝ := s.1 * s.2

/-- The epoch's growing wall has the rate `2 P Q`. -/
theorem vel_root (P Q : ℝ) : vel (root P Q) = ![-(P * Q), Q * (P + Q), P * (P + Q)] := by
  funext i; fin_cases i <;> simp [vel, root] <;> ring

/-- **The step is the bounce**: the velocities after the flip at the growing wall are those of the next pair, with the axes renamed. -/
theorem euc_is_flip (P Q : ℝ) : ∃ σ : Equiv.Perm (Fin 3), ∀ j, vel (flipAt 0 (root P Q)) j = vel (root (euc (P, Q)).1 (euc (P, Q)).2) (σ j) := by
  unfold euc
  split_ifs
  · refine ⟨Equiv.swap 0 1, fun j => ?_⟩
    have s2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    fin_cases j <;> simp [vel, flipAt, root, s2] <;> ring
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 0 2, fun j => ?_⟩
    have s0 : (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 := by decide
    have s1 : (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 0 := by decide
    have s2 : (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
    fin_cases j
    · show vel (flipAt 0 (root P Q)) 0 = vel _ ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0)
      rw [s0]; simp [vel, flipAt, root]
    · show vel (flipAt 0 (root P Q)) 1 = vel _ ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1)
      rw [s1]; simp [vel, flipAt, root] <;> ring
    · show vel (flipAt 0 (root P Q)) 2 = vel _ ((Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2)
      rw [s2]; simp [vel, flipAt, root] <;> ring

/-- **On `u = P/Q` the step is the map of Belinski, Khalatnikov and Lifshitz.** -/
theorem euc_bkl {P Q : ℝ} (hQ : 0 < Q) : (euc (P, Q)).1 / (euc (P, Q)).2 = RH.BilliardBound.bkl (P / Q) := by
  unfold euc RH.BilliardBound.bkl
  by_cases h : 2 * Q ≤ P
  · rw [if_pos h, if_pos ((le_div_iff₀ hQ).2 h)]; field_simp
  · rw [if_neg h, if_neg (fun k => h ((le_div_iff₀ hQ).1 k))]
    show Q / (P - Q) = _
    rw [show P / Q - 1 = (P - Q) / Q by field_simp, inv_div]

/-- Pairs in order. -/
def Ordered (s : ℝ × ℝ) : Prop := 0 ≤ s.2 ∧ s.2 ≤ s.1

theorem euc_ordered {s : ℝ × ℝ} (h : Ordered s) : Ordered (euc s) := by
  obtain ⟨h1, h2⟩ := h
  unfold euc
  split_ifs with k
  · exact ⟨h1, by show s.2 ≤ s.1 - s.2; linarith⟩
  · exact ⟨by show 0 ≤ s.1 - s.2; linarith, by show s.1 - s.2 ≤ s.2; linarith [not_le.1 k]⟩

theorem row_ordered {s : ℝ × ℝ} (h : Ordered s) (n : ℕ) : Ordered (euc^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact euc_ordered ih

/-- **Each flip cuts a square off the rectangle**: the rate `2PQ` falls by `2Q²`. -/
theorem square_cut (s : ℝ × ℝ) : area (euc s) = area s - s.2 ^ 2 := by
  unfold euc area; split_ifs <;> ring

theorem partial_squares (s : ℝ × ℝ) (n : ℕ) : ∑ k ∈ Finset.range n, (euc^[k] s).2 ^ 2 = area s - area (euc^[n] s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply', square_cut]; ring

theorem first_le {s : ℝ × ℝ} (h : Ordered s) (n : ℕ) : (euc^[n] s).1 ≤ s.1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := row_ordered h n
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    generalize euc^[n] s = t at h1 h2 ⊢
    unfold euc
    split_ifs
    · show t.1 - t.2 ≤ t.1; linarith
    · exact h2

/-- **The squares of the whole row fill the rectangle**, for every universe: `∑ Qₙ² = P₀ Q₀`. -/
theorem squares_fill {s : ℝ × ℝ} (h : Ordered s) : HasSum (fun n => (euc^[n] s).2 ^ 2) (area s) ∧ Tendsto (fun n => area (euc^[n] s)) atTop (𝓝 0) := by
  have pos : ∀ n, 0 ≤ area (euc^[n] s) := fun n => mul_nonneg ((row_ordered h n).1.trans (row_ordered h n).2) (row_ordered h n).1
  have sm : Summable fun n => (euc^[n] s).2 ^ 2 := summable_of_sum_range_le (c := area s) (fun n => sq_nonneg _) fun n => by rw [partial_squares]; linarith [pos n]
  have q0 : Tendsto (fun n => (euc^[n] s).2) atTop (𝓝 0) := by
    have := sm.tendsto_atTop_zero.sqrt
    rw [Real.sqrt_zero] at this
    exact this.congr fun n => Real.sqrt_sq (row_ordered h n).1
  have a0 : Tendsto (fun n => area (euc^[n] s)) atTop (𝓝 0) := by
    refine squeeze_zero pos (fun n => mul_le_mul_of_nonneg_right (first_le h n) (row_ordered h n).1) ?_
    simpa using q0.const_mul s.1
  refine ⟨(hasSum_iff_tendsto_nat_of_nonneg (fun n => sq_nonneg _) _).2 ?_, a0⟩
  simp only [partial_squares]
  simpa using a0.const_sub (area s)

/-- **Each flip is strictly slower than the one before**, as long as the row goes on. -/
theorem rates_fall {s : ℝ × ℝ} {n : ℕ} (hn : (euc^[n] s).2 ≠ 0) : area (euc^[n + 1] s) < area (euc^[n] s) := by
  rw [Function.iterate_succ_apply', square_cut]
  have : 0 < (euc^[n] s).2 ^ 2 := by positivity
  linarith

/-! ## 4. Which rows end -/

/-- On whole numbers the row ends. -/
theorem ends_nat (N : ℕ) : ∀ m n : ℕ, m + n ≤ N → n ≤ m → ∀ g : ℝ, ∃ k, (euc^[k] ((m : ℝ) * g, (n : ℝ) * g)).2 = 0 ∨ g ≤ 0 := by
  induction N with
  | zero => intro m n h _ g; exact ⟨0, Or.inl (by have : n = 0 := by omega
                                                  simp [this])⟩
  | succ N ih =>
    intro m n h hnm g
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Or.inl (by simp)⟩
    rcases le_or_gt g 0 with hg | hg
    · exact ⟨0, Or.inr hg⟩
    by_cases k : 2 * n ≤ m
    · obtain ⟨j, hj⟩ := ih (m - n) n (by omega) (by omega) g
      refine ⟨j + 1, ?_⟩
      have e : euc ((m : ℝ) * g, (n : ℝ) * g) = (((m - n : ℕ) : ℝ) * g, (n : ℝ) * g) := by
        have : 2 * ((n : ℝ) * g) ≤ (m : ℝ) * g := by
          have : (2 : ℝ) * n ≤ m := by exact_mod_cast k
          nlinarith
        rw [euc, if_pos this, Nat.cast_sub hnm]; simp only [Prod.mk.injEq, and_true]; ring
      rwa [Function.iterate_succ_apply, e]
    · obtain ⟨j, hj⟩ := ih n (m - n) (by omega) (by omega) g
      refine ⟨j + 1, ?_⟩
      have e : euc ((m : ℝ) * g, (n : ℝ) * g) = ((n : ℝ) * g, ((m - n : ℕ) : ℝ) * g) := by
        have : ¬ 2 * ((n : ℝ) * g) ≤ (m : ℝ) * g := by
          have : (m : ℝ) < 2 * n := by exact_mod_cast not_le.1 k
          rw [not_le]; nlinarith
        rw [euc, if_neg this, Nat.cast_sub hnm]; simp only [Prod.mk.injEq, true_and]; ring
      rwa [Function.iterate_succ_apply, e]

/-- Going back along the row takes whole multiples to whole multiples. -/
theorem back {s : ℝ × ℝ} {g : ℝ} : (∃ m n : ℕ, euc s = ((m : ℝ) * g, (n : ℝ) * g)) → ∃ m n : ℕ, s = ((m : ℝ) * g, (n : ℝ) * g) := by
  rintro ⟨m, n, h⟩
  unfold euc at h
  split_ifs at h
  · rw [Prod.mk.injEq] at h
    exact ⟨m + n, n, Prod.ext (by push_cast; linear_combination h.1 + h.2) h.2⟩
  · rw [Prod.mk.injEq] at h
    exact ⟨m + n, m, Prod.ext (by push_cast; linear_combination h.1 + h.2) h.1⟩

/-- **The row ends exactly when the two numbers have a common measure**, that is when `P₀/Q₀` is a fraction. -/
theorem row_ends_iff {s : ℝ × ℝ} (h : Ordered s) (h1 : 0 < s.1) : (∃ k, (euc^[k] s).2 = 0) ↔ ∃ (g : ℝ) (m n : ℕ), 0 < g ∧ s = ((m : ℝ) * g, (n : ℝ) * g) := by
  constructor
  · rintro ⟨k, hk⟩
    have b : ∀ k (s : ℝ × ℝ), (∃ m n : ℕ, euc^[k] s = ((m : ℝ) * (euc^[k] s).1, (n : ℝ) * (euc^[k] s).1)) → ∃ m n : ℕ, s = ((m : ℝ) * (euc^[k] s).1, (n : ℝ) * (euc^[k] s).1) := by
      intro k
      induction k with
      | zero => exact fun s h => h
      | succ k ih => intro s h; rw [Function.iterate_succ_apply] at h ⊢; exact back (ih _ h)
    obtain ⟨m, n, e⟩ := b k s ⟨1, 0, Prod.ext (by simp) (by simp [hk])⟩
    refine ⟨(euc^[k] s).1, m, n, lt_of_le_of_ne ((row_ordered h k).1.trans (row_ordered h k).2) fun h0 => ?_, e⟩
    rw [← h0, mul_zero, mul_zero] at e
    rw [e] at h1; exact lt_irrefl _ h1
  · rintro ⟨g, m, n, hg, rfl⟩
    have hnm : n ≤ m := by have := h.2; exact_mod_cast le_of_mul_le_mul_right this hg
    obtain ⟨k, hk⟩ := ends_nat (m + n) m n le_rfl hnm g
    exact ⟨k, hk.resolve_right (not_le.2 hg)⟩

/-- **A row that ends goes out through the Schwarzschild epoch**: the step before the end has `P = Q`, so `u = 1`. -/
theorem ends_at_schwarzschild {s : ℝ × ℝ} (hs : 0 < s.2) (h : (euc s).2 = 0) : s.1 = s.2 := by
  unfold euc at h
  split_ifs at h
  · exact absurd h hs.ne'
  · have : s.1 - s.2 = 0 := h
    linarith

/-! ## 5. The golden row -/

/-- **The row whose flips are all alike is the golden one**: `P, Q > 0` in order is carried by a flip to a multiple of itself exactly when `P = φ Q`, and then the multiple is `φ⁻¹`: each rate is the last one divided by `φ²`. -/
theorem golden_row {P Q : ℝ} (hQ : 0 < Q) (hPQ : Q ≤ P) : (∃ c : ℝ, euc (P, Q) = (c * P, c * Q)) ↔ P = goldenRatio * Q := by
  have hφ := Real.goldenRatio_sq
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  constructor
  · rintro ⟨c, h⟩
    unfold euc at h
    split_ifs at h with k
    · rw [Prod.mk.injEq] at h
      have h2 : c = 1 := by have := h.2; exact mul_right_cancel₀ hQ.ne' (by rw [one_mul]; exact this.symm)
      rw [h2] at h; linarith [h.1]
    · rw [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have e : P ^ 2 = P * Q + Q ^ 2 := by linear_combination P * h2 - Q * h1
      have f : (P - goldenRatio * Q) * (P + (goldenRatio - 1) * Q) = 0 := by linear_combination e - Q ^ 2 * hφ
      rcases mul_eq_zero.1 f with f | f
      · linarith
      · nlinarith [mul_pos (sub_pos.2 hφ1) hQ]
  · rintro rfl
    refine ⟨goldenRatio⁻¹, ?_⟩
    have hφ0 : goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    rw [euc, if_neg (by rw [not_le]; exact mul_lt_mul_of_pos_right hφ2 hQ), Prod.mk.injEq]
    constructor
    · show Q = _; field_simp
    · have hinv : goldenRatio⁻¹ = goldenRatio - 1 := inv_eq_of_mul_eq_one_right (by linear_combination hφ)
      show goldenRatio * Q - Q = _
      rw [hinv]; ring

/-- On the golden row each rate is the last divided by `φ²`. -/
theorem golden_rate (Q : ℝ) (hQ : 0 < Q) : area (euc (goldenRatio * Q, Q)) = area (goldenRatio * Q, Q) / goldenRatio ^ 2 := by
  have hφ := Real.goldenRatio_sq
  have hφ0 : goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  rw [square_cut, eq_div_iff (pow_ne_zero 2 hφ0)]
  show (goldenRatio * Q * Q - Q ^ 2) * goldenRatio ^ 2 = goldenRatio * Q * Q
  linear_combination (Q ^ 2 * goldenRatio) * hφ

/-! ## 6. Frobenius along the row -/

/-- **What a flip does to Frobenius.** The epoch of the coprime whole numbers `P, Q` has the Frey curve of `Q + P`; the flip makes it that of `−Q + P`. At an odd prime of `Q` Frobenius's sign is the same before and after. At an odd prime of `P` it is
multiplied by `(−1/p)`. -/
theorem flip_frobenius {p : ℕ} [hp : Fact p.Prime] {P Q : ℤ} (h : IsCoprime P Q) :
    ((p : ℤ) ∣ Q → RH.FreyCollapse.frobSign p (-Q) P = RH.FreyCollapse.frobSign p Q P) ∧
      ((p : ℤ) ∣ P → RH.FreyCollapse.frobSign p (-Q) P = legendreSym p (-1) * RH.FreyCollapse.frobSign p Q P) := by
  constructor
  · intro hQ
    have q0 : (Q : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q p).2 hQ
    simp [RH.FreyCollapse.frobSign, RH.FreyCollapse.freyC, q0]
  · intro hP
    have p0 : (P : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd P p).2 hP
    have q0 : (Q : ZMod p) ≠ 0 := fun k => by
      have h1 := h.isUnit_of_dvd' hP ((ZMod.intCast_zmod_eq_zero_iff_dvd Q p).1 k)
      exact hp.out.one_lt.ne' (by simpa using Int.isUnit_iff_natAbs_eq.1 h1)
    simp only [RH.FreyCollapse.frobSign, RH.FreyCollapse.freyC, p0, legendreSym, Int.cast_neg, neg_eq_zero, if_neg q0, if_true, neg_neg, Int.cast_one]
    rw [← map_mul]; congr 1; ring

/-- **The flip reverses Frobenius at the primes `3 (mod 4)` of the number it keeps**, and nowhere else among the primes of its wall. -/
theorem flip_reverses {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {P Q : ℤ} (h : IsCoprime P Q) (hP : (p : ℤ) ∣ P) :
    (p % 4 = 3 → RH.FreyCollapse.frobSign p (-Q) P = -RH.FreyCollapse.frobSign p Q P) ∧ (p % 4 = 1 → RH.FreyCollapse.frobSign p (-Q) P = RH.FreyCollapse.frobSign p Q P) := by
  rw [(flip_frobenius h).2 hP, legendreSym.at_neg_one hp2]
  exact ⟨fun k => by rw [ZMod.χ₄_nat_three_mod_four k, neg_one_mul], fun k => by rw [ZMod.χ₄_nat_one_mod_four k, one_mul]⟩

end RH.SpinningTop
