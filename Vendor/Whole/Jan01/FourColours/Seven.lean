import Vendor.Whole.Jan01.FourColours.FamilyShape

/-!
# Breaking `E₆` to `SO(10)` frees seven numbers and no shape

**In plain words.** `RH.FamilyCoupling.one_coupling`: three matter fields of `E₈` have one coupling that `SU(3) × E₆` keeps. Keep only `SU(3) × SO(10)`. Each family is then three kinds of field, `16`, `10` and `1` of `SO(10)`, told apart by the sum `kind x = x₀ + x₁ + x₂`, which is `−1`, `2` and `−4`. How many couplings are there now?

* `KeptTen T`: what the roots of `SU(3) × SO(10)` keep, `small`, with the charges of that group. `Kept.ten`: what `SU(3) × E₆` keeps is among them.
* **`seven_couplings`**: such a coupling is exactly a sum of seven fixed ones, `basis k`, with seven free numbers, each used once: `16·16·10` and `10·10·1`, each with the three places where the odd field can stand, and `1·1·1`. The first six are the one coupling of `E₈` cut by kind; the seventh, three singlets, is not in `E₈`'s bracket, since the three roots do not add up to zero.
* `KeptTen.families`: and each of them still has the shape of `FamilyShape.lean`, three different families and the levels `0, m, m` for a pair that stands alone.
* `e8_is_six`: `E₈`'s coupling is the first six with one number. **`symmetric_three`**: a coupling that stays the same when its three places go round, as for three copies of one matter field, has three numbers: one for `16·16·10`, one for `10·10·1`, one for `1·1·1`.

**How it goes.** The proof is the one of `one_coupling`: the simple roots raise `x`, then `y`, to the top. Now the top of `x` is one of three, one for each kind, and the top of `y` is then forced by the kind, which gives seven ends. No list of the 81.

**A correction.** The scout's count for this was sixteen (`CascadeScout/NOTES.md`, item 6). Sixteen is the count for the signed reflections in the roots of `SU(3) × SO(10)`, a finite group; recomputed here in Python, it is the seven above and nine more, all with fields whose `SO(10)` charges do not add up to zero, such as `1·16·16`. The group itself does not keep those nine. For `SU(3) × E₆` the two
counts agree, one and one.

**What is not here.** `SU(5)` or the Standard Model's group in the place of `SO(10)`: the same argument, with more kinds.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.FourColours

open Finset Matrix RH.GluedGenus RH.ThesisCh8
open RH.FamilyCoupling

/-! ## 1. The smaller group -/

/-- `−1`, `2`, `−4` on the `16`, the `10` and the `1` of `SO(10)`. -/
def kind (x : V8) : ℤ := x 0 + x 1 + x 2

/-- A root of `SU(3) × SO(10)`: a gauge root that does not change the kind. -/
def small (r : V8) : Prop := Gauge r ∧ kind r = 0

/-- The charges of `SU(3) × SO(10)` add up to nothing. -/
def Flat (s : V8) : Prop := (s 0 = s 1 ∧ s 1 = s 2) ∧ s 3 = 0 ∧ s 4 = 0 ∧ s 5 = 0 ∧ s 6 = 0 ∧ s 7 = 0

/-- **A coupling that `SU(3) × SO(10)` keeps.** -/
structure KeptTen (T : V8 → V8 → V8 → ℂ) : Prop where
  charge : ∀ x y z, Matter x → Matter y → Matter z → ¬ Flat (x + y + z) → T x y z = 0
  turn : ∀ r, small r → ∀ x y z, Matter x → Matter y → Matter z → turned T r x y z = 0

theorem Kept.ten {T : V8 → V8 → V8 → ℂ} (K : Kept T) : KeptTen T :=
  ⟨fun _ _ _ hx hy hz h => kept_zero K hx hy hz fun e => h (by rw [e]; exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩), fun r hr => K.turn r hr.1⟩

/-- The roots of the family `SU(3)` are in it, so all of `FamilyShape.lean` holds. -/
theorem KeptTen.families {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) : FamilyKept T := fun r hr => K.turn r ⟨Or.inr hr, (mem_filter.1 hr).2.2.2.2.2.2⟩

theorem small_cases {r : V8} (h : small r) : (r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0) ∨ (r 3 = 0 ∧ r 4 = 0 ∧ r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 0 ∧ r 0 + r 1 + r 2 = 0) := by
  obtain ⟨g | g, k⟩ := h
  · left; have := (mem_filter.1 g).2; unfold kind at k; omega
  · right; exact (mem_filter.1 g).2

/-- A root of the group is at right angles to what is flat. -/
theorem flat_ip {r s : V8} (hr : small r) (hs : Flat s) : ip r s = 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7⟩ := hs
  rw [ip_expand, h3, h4, h5, h6, h7]
  rcases small_cases hr with ⟨a, b, c⟩ | ⟨-, -, -, -, -, a⟩
  · rw [a, b, c]; ring
  · rw [← h2, h1]; linear_combination s 1 * a

theorem simple_small (k : Fin 8) (h : k ≠ 7) : small (simple k) := ⟨simple_gauge k, by revert h; revert k; decide⟩

theorem kind_step {r : V8} (hr : small r) (x : V8) : kind (x + r) = kind x := by
  have := hr.2; unfold kind at *; simp only [Pi.add_apply]; omega

/-! ## 2. Raising to the top -/

variable {S : V8 → V8 → V8 → ℂ}

theorem raise_one (K : KeptTen S) {r x y z : V8} (hr : small r) (hx : Matter x) (hy : Matter y) (hz : Matter z) (s : Flat (x + y + z)) (h : ip r x = -4)
    (H : ∀ y' z', Matter y' → Matter z' → x + r + y' + z' = x + y + z → S (x + r) y' z' = 0) : S x y z = 0 := by
  have e := flat_ip hr s
  rw [ip_add_right, ip_add_right] at e
  have hx' := step hr.1 hx h
  rcases val hr.1 hy with a | a | a <;> rcases val hr.1 hz with b | b | b <;> try omega
  · have hz' : Matter (z + -r) := step hr.1.neg hz (by rw [ip_neg_left, b])
    have t := K.turn r hr x y (z + -r) hx hy hz'
    have n : ¬ Matter (y + r) := fun c => by have := (step_iff hr.1 hy).1 c; omega
    rw [turned, if_pos hx', if_neg n, H _ _ hy hz' (by abel), neg_add_cancel_right, if_pos hz, mul_zero, add_zero, zero_add] at t
    exact (mul_eq_zero.1 t).resolve_left (sgn_ne _ _)
  · have hy' : Matter (y + -r) := step hr.1.neg hy (by rw [ip_neg_left, a])
    have t := K.turn r hr x (y + -r) z hx hy' hz
    have n : ¬ Matter (z + r) := fun c => by have := (step_iff hr.1 hz).1 c; omega
    rw [turned, if_pos hx', if_neg n, H _ _ hy' hz (by abel), neg_add_cancel_right, if_pos hy, mul_zero, add_zero, zero_add] at t
    exact (mul_eq_zero.1 t).resolve_left (sgn_ne _ _)

theorem raise_two (K : KeptTen S) {r x y z : V8} (hr : small r) (hx : Matter x) (hy : Matter y) (hz : Matter z) (s : Flat (x + y + z)) (h0 : ip r x = 0) (h : ip r y = -4)
    (H : ∀ z', Matter z' → x + (y + r) + z' = x + y + z → S x (y + r) z' = 0) : S x y z = 0 := by
  have e := flat_ip hr s
  rw [ip_add_right, ip_add_right] at e
  have hy' := step hr.1 hy h
  have hz' : Matter (z + -r) := step hr.1.neg hz (by rw [ip_neg_left]; omega)
  have t := K.turn r hr x y (z + -r) hx hy hz'
  have n : ¬ Matter (x + r) := fun c => by have := (step_iff hr.1 hx).1 c; omega
  rw [turned, if_neg n, if_pos hy', H _ hz' (by abel), neg_add_cancel_right, if_pos hz, mul_zero, zero_add, zero_add] at t
  exact (mul_eq_zero.1 t).resolve_left (sgn_ne _ _)

/-- The seven ends: the first field at the top of its kind, and the second as high as it then can be. -/
def topX : Fin 7 → V8 := ![![1, -1, -1, 1, 1, 1, 1, 1], ![1, -1, -1, 1, 1, 1, 1, 1], ![2, 0, 0, 2, 0, 0, 0, 0], ![2, 0, 0, 2, 0, 0, 0, 0], ![2, 0, 0, 2, 0, 0, 0, 0], ![0, -2, -2, 0, 0, 0, 0, 0], ![0, -2, -2, 0, 0, 0, 0, 0]]
def topY : Fin 7 → V8 := ![![-1, 1, -1, 1, -1, -1, -1, -1], ![0, 2, 0, 0, 0, 0, 0, -2], ![-1, 1, -1, -1, 1, 1, 1, -1], ![0, 2, 0, -2, 0, 0, 0, 0], ![-2, 0, -2, 0, 0, 0, 0, 0], ![0, 2, 0, 2, 0, 0, 0, 0], ![-2, 0, -2, 0, 0, 0, 0, 0]]
def topZ : Fin 7 → V8 := ![![0, 0, 2, -2, 0, 0, 0, 0], ![-1, -1, 1, -1, -1, -1, -1, 1], ![-1, -1, 1, -1, -1, -1, -1, 1], ![-2, -2, 0, 0, 0, 0, 0, 0], ![0, 0, 2, -2, 0, 0, 0, 0], ![0, 0, 2, -2, 0, 0, 0, 0], ![-2, -2, 0, 0, 0, 0, 0, 0]]

theorem top_matter (k : Fin 7) : Matter (topX k) ∧ Matter (topY k) ∧ Matter (topZ k) := by
  refine ⟨matter_of ?_ ?_, matter_of ?_ ?_, matter_of ?_ ?_⟩
  · fin_cases k <;> exact root_of (by decide) (by decide) (by decide)
  · revert k; decide
  · fin_cases k <;> exact root_of (by decide) (by decide) (by decide)
  · revert k; decide
  · fin_cases k <;> exact root_of (by decide) (by decide) (by decide)
  · revert k; decide

/-- The entries of a matter root: all `±1`, or all `0, ±2` with two that are not zero. -/
theorem shape_of {x : V8} (hx : Matter x) : (∀ i, x i = 1 ∨ x i = -1) ∨ ((∀ i, x i = 0 ∨ x i = 2 ∨ x i = -2) ∧
    |x 0| + |x 1| + |x 2| + |x 3| + |x 4| + |x 5| + |x 6| + |x 7| = 4) := by
  rcases entries hx.1 with e | e
  · exact Or.inl e
  · right
    refine ⟨fun i => by rcases e i with q | q | q <;> simp [q.1], ?_⟩
    have n := hx.norm
    rw [ip_expand] at n
    have a : ∀ i, 2 * |x i| = x i * x i := fun i => by rcases e i with q | q | q <;> rw [q.2, q.1] <;> norm_num
    have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4; have a5 := a 5; have a6 := a 6; have a7 := a 7
    linarith

/-- What no simple root of `SU(3) × SO(10)` at right angles to `x` raises, in coordinates. -/
theorem not_raised {x : V8} (hx : Matter x) (k : Fin 8) (h : ip (simple k) x ≠ -4) : 0 ≤ ip (simple k) x := by
  rcases val (simple_gauge k) hx with e | e | e <;> omega

/-- **The top of each kind.** -/
theorem tops_first {x : V8} (hx : Matter x) (h : ∀ k, k ≠ 7 → ip (simple k) x ≠ -4) : x = topX 0 ∨ x = topX 2 ∨ x = topX 5 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, -⟩ := simple_ip x
  have v := fun k hk => not_raised hx k (h k hk)
  have v0 := v 0 (by decide); have v1 := v 1 (by decide); have v2 := v 2 (by decide); have v3 := v 3 (by decide); have v4 := v 4 (by decide); have v5 := v 5 (by decide); have v6 := v 6 (by decide)
  rw [s0] at v0; rw [s1] at v1; rw [s2] at v2; rw [s3] at v3; rw [s4] at v4; rw [s5] at v5; rw [s6] at v6
  have c := matter_cases hx
  have l := hx.lat.2
  rw [Fin.sum_univ_eight] at l
  clear v h s0 s1 s2 s3 s4 s5 s6
  rcases shape_of hx with e | ⟨e, n⟩
  · left
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
    have f : x 0 = 1 ∧ x 1 = -1 ∧ x 2 = -1 := by clear * - c v0 v1 e0 e1 e2; omega
    have g6 : x 6 = 1 := by clear * - v5 v6 e6 e7; omega
    have g : x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1 := by clear * - g6 v2 v3 v4 e3 e4 e5; omega
    have g7 : x 7 = 1 := by clear * - l f g g6 e7; omega
    funext i; fin_cases i <;> simp [topX, f, g, g6, g7]
  · right
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
    have f : (x 0 = 2 ∧ x 1 = 0 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 1 = -2 ∧ x 2 = -2) := by clear * - c v0 v1 e0 e1 e2; omega
    have p3 : 0 ≤ x 3 := by clear * - v2 v3 v4 v5 v6; omega
    have p4 : 0 ≤ x 4 := by clear * - v2 v3 v4 v5 v6; omega
    have p5 : 0 ≤ x 5 := by clear * - v2 v3 v4 v5 v6; omega
    have p6 : 0 ≤ x 6 := by clear * - v2 v3 v4 v5 v6; omega
    rw [abs_of_nonneg p3, abs_of_nonneg p4, abs_of_nonneg p5, abs_of_nonneg p6] at n
    have p7 := abs_nonneg (x 7)
    rcases f with ⟨f0, f1, f2⟩ | ⟨f0, f1, f2⟩ <;> rw [f0, f1, f2] at n <;> norm_num at n
    · left
      have q7 : x 7 = 0 := by
        by_contra q; have : 2 ≤ |x 7| := by rcases e7 with r | r | r <;> rw [r] at q ⊢ <;> first | norm_num at q ⊢ | norm_num at q
        omega
      rw [q7] at n; norm_num at n
      have g : x 3 = 2 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by clear * - n v2 v3 v4 p3 p4 p5 p6 e3 e4; omega
      funext i; fin_cases i <;> simp [topX, f0, f1, f2, g, q7]
    · right
      have q7 : x 7 = 0 := abs_eq_zero.1 (by clear * - n p3 p4 p5 p6 p7; omega)
      have g : x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by clear * - n p3 p4 p5 p6 p7; omega
      funext i; fin_cases i <;> simp [topX, f0, f1, f2, g, q7]

/-- The arithmetic of a matter root with entries `0, ±2`: among any three places outside the first three at most one is filled, and none if the kind is the singlet's. -/
theorem few {x : V8} (hx : Matter x) (e : ∀ i, x i = 0 ∨ x i = 2 ∨ x i = -2) (n : |x 0| + |x 1| + |x 2| + |x 3| + |x 4| + |x 5| + |x 6| + |x 7| = 4) :
    (kind x = 2 ∧ |x 3| + |x 4| + |x 5| + |x 6| + |x 7| = 2) ∨ (kind x = -4 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0) := by
  have c := matter_cases hx
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  have a : ∀ i, |x i| = 0 ∧ x i = 0 ∨ |x i| = 2 ∧ (x i = 2 ∨ x i = -2) := fun i => by rcases e i with q | q | q <;> rw [q] <;> norm_num
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4; have a5 := a 5; have a6 := a 6; have a7 := a 7
  have p3 := abs_nonneg (x 3); have p4 := abs_nonneg (x 4); have p5 := abs_nonneg (x 5); have p6 := abs_nonneg (x 6); have p7 := abs_nonneg (x 7)
  unfold kind
  clear a e
  have k : (x 0 + x 1 + x 2 = 2 ∧ |x 0| + |x 1| + |x 2| = 2) ∨ (x 0 + x 1 + x 2 = -4 ∧ |x 0| + |x 1| + |x 2| = 4) := by clear a3 a4 a5 a6 a7 n p3 p4 p5 p6 p7; omega
  clear a0 a1 a2 e0 e1 e2 c
  rcases k with ⟨k, l⟩ | ⟨k, l⟩
  · left; exact ⟨k, by omega⟩
  · right; exact ⟨k, by omega, by omega, by omega, by omega, by omega⟩

/-- Signs that do not rise, from `−1` down. -/
theorem all_down {a b c d e : ℤ} (h1 : 0 ≤ 2 * a - 2 * b) (h2 : 0 ≤ 2 * b - 2 * c) (h3 : 0 ≤ 2 * c - 2 * d) (h4 : 0 ≤ 2 * d - 2 * e) (ha : a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) : b = -1 ∧ c = -1 ∧ d = -1 ∧ e = -1 := by
  have b1 : b = -1 := by omega
  have c1 : c = -1 := by omega
  have d1 : d = -1 := by omega
  exact ⟨b1, c1, d1, by omega⟩

/-- A spinor has the kind `−1`. -/
theorem spinor_kind {a b c : ℤ} (h : (a = b + 2 ∧ a = c + 2) ∨ (b = a + 2 ∧ b = c + 2) ∨ (c = a + 2 ∧ c = b + 2)) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) : a + b + c = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega

/-- If five sizes add up to two and one of them is two, the others are zero. -/
theorem rest_zero {a b c d e : ℤ} (h : |a| + |b| + |c| + |d| + |e| = 2) (ha : a = 2 ∨ a = -2) : b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have q : |a| = 2 := by rcases ha with rfl | rfl <;> norm_num
  have := abs_nonneg b; have := abs_nonneg c; have := abs_nonneg d; have := abs_nonneg e
  exact ⟨abs_eq_zero.1 (by omega), abs_eq_zero.1 (by omega), abs_eq_zero.1 (by omega), abs_eq_zero.1 (by omega)⟩

set_option maxHeartbeats 600000 in
/-- The second field, when the first is the top of the `16`. -/
theorem second_0 {x y z : V8} (hx : x = topX 0) (hy : Matter y) (hz : Matter z) (s : Flat (x + y + z))
    (h : ∀ k, k ≠ 7 → ip (simple k) x = 0 → ip (simple k) y ≠ -4) : ∃ k, x = topX k ∧ y = topY k ∧ z = topZ k := by
  obtain ⟨-, s1, s2, s3, s4, s5, s6, -⟩ := simple_ip y
  have v := fun k hk h0 => not_raised hy k (h k hk h0)
  have c := matter_cases hy
  have cz := matter_cases hz
  have l := hy.lat.2
  rw [Fin.sum_univ_eight] at l
  have lz := hz.lat.2
  rw [Fin.sum_univ_eight] at lz
  obtain ⟨⟨t0, t1⟩, t3, t4, t5, t6, t7⟩ := s
  simp only [Pi.add_apply] at t0 t1 t3 t4 t5 t6 t7
  have sy := shape_of hy
  have sz := shape_of hz
  have fy := few hy; have fz := few hz
  have ab : ∀ {a : ℤ}, (a = 0 ∨ a = 2 ∨ a = -2) → |a| = 0 ∧ a = 0 ∨ |a| = 2 ∧ (a = 2 ∨ a = -2) := fun {a} h => by rcases h with q | q | q <;> rw [q] <;> norm_num
  have fin : ∀ k : Fin 7, x = topX k → (∀ i, y i = topY k i) → (∀ i, z i = topZ k i) → ∃ k, x = topX k ∧ y = topY k ∧ z = topZ k := fun k a b c => ⟨k, a, funext b, funext c⟩
  subst hx
  have v1 := v 1 (by decide) (by decide); have v2 := v 2 (by decide) (by decide); have v3 := v 3 (by decide) (by decide); have v4 := v 4 (by decide) (by decide); have v5 := v 5 (by decide) (by decide)
  rw [s1] at v1; rw [s2] at v2; rw [s3] at v3; rw [s4] at v4; rw [s5] at v5
  simp [topX] at t0 t1 t3 t4 t5 t6 t7
  clear v h s1 s2 s3 s4 s5 s6
  rcases sy with e | ⟨e, n⟩
  · have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
    rcases sz with g | ⟨g, m⟩
    · exfalso; have := g 3; omega
    · have g3 := ab (g 3); have g4 := ab (g 4); have g5 := ab (g 5); have g6 := ab (g 6); have g7 := ab (g 7); have g0 := g 0; have g1 := g 1; have g2 := g 2
      have q := fz g m
      unfold kind at q
      clear fy fz e g ab m
      have y3 : y 3 = 1 := by
        rcases e3 with q3 | q3
        · exact q3
        · exfalso
          obtain ⟨a4, a5, a6, a7⟩ := all_down v2 v3 v4 v5 q3 e4 e5 e6 e7
          have f := spinor_kind c e0 e1 e2
          rw [q3, a4, a5, a6, a7] at l
          clear q g3 g4 g5 g6 g7 g0 g1 g2 v1 v2 v3 v4 v5 c cz lz e0 e1 e2 t0 t1 t3 t4 t5 t6 t7
          omega
      have z3 : z 3 = -2 := by rw [y3] at t3; linarith
      have zz : z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0 ∧ z 7 = 0 := by
        rcases q with ⟨-, w⟩ | ⟨-, w, -⟩
        · exact rest_zero w (Or.inr z3)
        · rw [z3] at w; norm_num at w
      have yy : y 4 = -1 ∧ y 5 = -1 ∧ y 6 = -1 ∧ y 7 = -1 := by
        obtain ⟨z4, z5, z6, z7⟩ := zz
        rw [z4] at t4; rw [z5] at t5; rw [z6] at t6; rw [z7] at t7
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have zk : z 0 + z 1 + z 2 = 2 := by
        rcases q with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact h
        · rw [z3] at h; norm_num at h
      have f := spinor_kind c e0 e1 e2
      have y0 : y 0 = -1 ∧ y 1 = 1 ∧ y 2 = -1 := by clear * - c cz t0 t1 v1 f zk; omega
      have z0 : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 2 := by clear * - t0 t1 y0 zk; omega
      refine fin 0 rfl (fun i => ?_) fun i => ?_ <;> fin_cases i <;> simp [topY, topZ, y3, z3, zz, yy, y0, z0]
  · have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := ab (e 3); have e4 := ab (e 4); have e5 := ab (e 5); have e6 := ab (e 6); have e7 := ab (e 7)
    have q := fy e n
    unfold kind at q
    rcases sz with g | ⟨g, m⟩
    · have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3; have g4 := g 4; have g5 := g 5; have g6 := g 6; have g7 := g 7
      clear fy fz e g ab n
      rcases q with ⟨q, w⟩ | ⟨q, w⟩
      · have y7 : y 7 = -2 := by
          by_contra q7
          have : y 7 = 0 := by clear * - v2 v3 v4 v5 t3 g3 e7 e6 q7 t6 t7 g6 g7; omega
          have b : y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 ∧ y 6 = 0 := by clear * - v2 v3 v4 v5 this t3 g3; omega
          rw [b.1, b.2.1, b.2.2.1, b.2.2.2, this] at w; norm_num at w
        have yy : y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 ∧ y 6 = 0 := rest_zero (by rw [← w]; ring) (Or.inr y7)
        have zz : z 3 = -1 ∧ z 4 = -1 ∧ z 5 = -1 ∧ z 6 = -1 ∧ z 7 = 1 := by clear * - t3 t4 t5 t6 t7 yy y7; omega
        clear w e3 e4 e5 e6 e7
        have y0 : y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 0 ∧ z 0 = -1 ∧ z 1 = -1 ∧ z 2 = 1 := by clear * - c cz t0 t1 v1 e0 e1 e2 g0 g1 g2 q; omega
        refine fin 1 rfl (fun i => ?_) fun i => ?_ <;> fin_cases i <;> simp [topY, topZ, y7, zz, yy, y0]
      · exfalso; clear e3 e4 e5 e6 e7; omega
    · exfalso; have := g 3; omega

/-- The second field, when the first is the top of the `10`. -/
theorem second_1 {x y z : V8} (hx : x = topX 2) (hy : Matter y) (hz : Matter z) (s : Flat (x + y + z))
    (h : ∀ k, k ≠ 7 → ip (simple k) x = 0 → ip (simple k) y ≠ -4) : ∃ k, x = topX k ∧ y = topY k ∧ z = topZ k := by
  obtain ⟨-, s1, s2, s3, s4, s5, s6, -⟩ := simple_ip y
  have v := fun k hk h0 => not_raised hy k (h k hk h0)
  have c := matter_cases hy
  have cz := matter_cases hz
  have l := hy.lat.2
  rw [Fin.sum_univ_eight] at l
  have lz := hz.lat.2
  rw [Fin.sum_univ_eight] at lz
  obtain ⟨⟨t0, t1⟩, t3, t4, t5, t6, t7⟩ := s
  simp only [Pi.add_apply] at t0 t1 t3 t4 t5 t6 t7
  have sy := shape_of hy
  have sz := shape_of hz
  have fy := few hy; have fz := few hz
  have ab : ∀ {a : ℤ}, (a = 0 ∨ a = 2 ∨ a = -2) → |a| = 0 ∧ a = 0 ∨ |a| = 2 ∧ (a = 2 ∨ a = -2) := fun {a} h => by rcases h with q | q | q <;> rw [q] <;> norm_num
  have fin : ∀ k : Fin 7, x = topX k → (∀ i, y i = topY k i) → (∀ i, z i = topZ k i) → ∃ k, x = topX k ∧ y = topY k ∧ z = topZ k := fun k a b c => ⟨k, a, funext b, funext c⟩
  subst hx
  have v1 := v 1 (by decide) (by decide); have v3 := v 3 (by decide) (by decide); have v4 := v 4 (by decide) (by decide); have v5 := v 5 (by decide) (by decide); have v6 := v 6 (by decide) (by decide)
  rw [s1] at v1; rw [s3] at v3; rw [s4] at v4; rw [s5] at v5; rw [s6] at v6
  simp [topX] at t0 t1 t3 t4 t5 t6 t7
  clear v h s1 s2 s3 s4 s5 s6
  rcases sy with e | ⟨e, n⟩
  · have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
    rcases sz with g | ⟨g, m⟩
    · have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3
      clear fy fz e g ab
      have y3 : y 3 = -1 := by clear * - t3 e3 g3; omega
      have yy : y 4 = 1 ∧ y 5 = 1 ∧ y 6 = 1 := by clear * - v3 v4 v5 v6 e4 e5 e6 e7; omega
      have y7 : y 7 = -1 := by
        have f := spinor_kind c e0 e1 e2
        clear * - l f yy y3 e7; omega
      have y0 : y 0 = -1 ∧ y 1 = 1 ∧ y 2 = -1 ∧ z 0 = -1 ∧ z 1 = -1 ∧ z 2 = 1 := by clear * - c cz t0 t1 v1 e0 e1 e2 g0 g1 g2; omega
      have zz : z 3 = -1 ∧ z 4 = -1 ∧ z 5 = -1 ∧ z 6 = -1 ∧ z 7 = 1 := by clear * - t3 t4 t5 t6 t7 yy y7 y3; omega
      refine fin 2 rfl (fun i => ?_) fun i => ?_ <;> fin_cases i <;> simp [topY, topZ, y3, y7, zz, yy, y0]
    · exfalso; have := g 4; omega
  · have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := ab (e 3); have e4 := ab (e 4); have e5 := ab (e 5); have e6 := ab (e 6); have e7 := ab (e 7)
    have q := fy e n
    unfold kind at q
    rcases sz with g | ⟨g, m⟩
    · exfalso; have := g 4; omega
    · have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := ab (g 3); have g4 := ab (g 4); have g5 := ab (g 5); have g6 := ab (g 6); have g7 := ab (g 7)
      have p := fz g m
      unfold kind at p
      clear fy fz e g ab n m
      rcases q with ⟨q, w⟩ | ⟨q, w⟩
      · have y3 : y 3 = -2 := by
          rcases p with ⟨p, r⟩ | ⟨p, r⟩
          · exfalso
            have a : y 3 = -2 ∨ (y 3 = 0 ∧ z 3 = -2) := by clear * - t3 e3 g3; omega
            rcases a with a | ⟨a, b⟩
            · obtain ⟨b4, b5, b6, b7⟩ := rest_zero w (Or.inr a)
              have zz : z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0 ∧ z 7 = 0 := by clear * - t3 t4 t5 t6 t7 a b4 b5 b6 b7; omega
              rw [zz.1, zz.2.1, zz.2.2.1, zz.2.2.2.1, zz.2.2.2.2] at r; norm_num at r
            · obtain ⟨b4, b5, b6, b7⟩ := rest_zero r (Or.inr b)
              have yy : y 4 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0 := by clear * - t4 t5 t6 t7 b4 b5 b6 b7; omega
              rw [a, yy.1, yy.2.1, yy.2.2.1, yy.2.2.2] at w; norm_num at w
          · clear w e3 e4 e5 e6 e7 g3 g4 g5 g6 g7; omega
        have yy : y 4 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0 := rest_zero w (Or.inr y3)
        have zz : z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0 ∧ z 7 = 0 := by clear * - t3 t4 t5 t6 t7 yy y3; omega
        have p' : z 0 + z 1 + z 2 = -4 := by
          rcases p with ⟨p, r⟩ | ⟨p, r⟩
          · exfalso; rw [zz.1, zz.2.1, zz.2.2.1, zz.2.2.2.1, zz.2.2.2.2] at r; norm_num at r
          · exact p
        clear p w e3 e4 e5 e6 e7 g3 g4 g5 g6 g7
        have y0 : y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 0 ∧ z 0 = -2 ∧ z 1 = -2 ∧ z 2 = 0 := by clear * - c cz t0 t1 v1 e0 e1 e2 g0 g1 g2 q p'; omega
        refine fin 3 rfl (fun i => ?_) fun i => ?_ <;> fin_cases i <;> simp [topY, topZ, y3, zz, yy, y0]
      · have zz : z 3 = -2 ∧ z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0 ∧ z 7 = 0 := by clear e3 e4 e5 e6 e7 g3 g4 g5 g6 g7 p; omega
        have p' : z 0 + z 1 + z 2 = 2 := by
          rcases p with ⟨p, r⟩ | ⟨p, r⟩
          · exact p
          · exfalso; omega
        clear p e3 e4 e5 e6 e7 g3 g4 g5 g6 g7
        have y0 : y 0 = -2 ∧ y 1 = 0 ∧ y 2 = -2 ∧ z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 2 := by clear * - c cz t0 t1 v1 e0 e1 e2 g0 g1 g2 q p'; omega
        refine fin 4 rfl (fun i => ?_) fun i => ?_ <;> fin_cases i <;> simp [topY, topZ, w, zz, y0]

/-- The second field, when the first is the singlet. -/
theorem second_2 {x y z : V8} (hx : x = topX 5) (hy : Matter y) (hz : Matter z) (s : Flat (x + y + z))
    (h : ∀ k, k ≠ 7 → ip (simple k) x = 0 → ip (simple k) y ≠ -4) : ∃ k, x = topX k ∧ y = topY k ∧ z = topZ k := by
  obtain ⟨-, s1, s2, s3, s4, s5, s6, -⟩ := simple_ip y
  have v := fun k hk h0 => not_raised hy k (h k hk h0)
  have c := matter_cases hy
  have cz := matter_cases hz
  have l := hy.lat.2
  rw [Fin.sum_univ_eight] at l
  have lz := hz.lat.2
  rw [Fin.sum_univ_eight] at lz
  obtain ⟨⟨t0, t1⟩, t3, t4, t5, t6, t7⟩ := s
  simp only [Pi.add_apply] at t0 t1 t3 t4 t5 t6 t7
  have sy := shape_of hy
  have sz := shape_of hz
  have fy := few hy; have fz := few hz
  have ab : ∀ {a : ℤ}, (a = 0 ∨ a = 2 ∨ a = -2) → |a| = 0 ∧ a = 0 ∨ |a| = 2 ∧ (a = 2 ∨ a = -2) := fun {a} h => by rcases h with q | q | q <;> rw [q] <;> norm_num
  have fin : ∀ k : Fin 7, x = topX k → (∀ i, y i = topY k i) → (∀ i, z i = topZ k i) → ∃ k, x = topX k ∧ y = topY k ∧ z = topZ k := fun k a b c => ⟨k, a, funext b, funext c⟩
  subst hx
  have v1 := v 1 (by decide) (by decide); have v2 := v 2 (by decide) (by decide); have v3 := v 3 (by decide) (by decide); have v4 := v 4 (by decide) (by decide); have v5 := v 5 (by decide) (by decide); have v6 := v 6 (by decide) (by decide)
  rw [s1] at v1; rw [s2] at v2; rw [s3] at v3; rw [s4] at v4; rw [s5] at v5; rw [s6] at v6
  simp [topX] at t0 t1 t3 t4 t5 t6 t7
  clear v h s1 s2 s3 s4 s5 s6
  rcases sy with e | ⟨e, n⟩
  · have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
    exfalso
    rcases sz with g | ⟨g, m⟩
    · have g0 := g 0; have g1 := g 1; have g2 := g 2
      have f := spinor_kind c e0 e1 e2; have f' := spinor_kind cz g0 g1 g2
      have y6 : y 6 = 1 := by clear * - v5 v6 e6 e7; omega
      have yy : y 3 = 1 ∧ y 4 = 1 ∧ y 5 = 1 := by clear * - y6 v2 v3 v4 e3 e4 e5; omega
      have y7 : y 7 = 1 := by clear * - l f y6 yy e7; omega
      clear * - lz f' y6 yy y7 t3 t4 t5 t6 t7; omega
    · have := g 3; omega
  · have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := ab (e 3); have e4 := ab (e 4); have e5 := ab (e 5); have e6 := ab (e 6); have e7 := ab (e 7)
    have q := fy e n
    unfold kind at q
    rcases sz with g | ⟨g, m⟩
    · exfalso; have := g 4; omega
    · have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := ab (g 3)
      have p := fz g m
      unfold kind at p
      clear fy fz e g ab n m
      rcases q with ⟨q, w⟩ | ⟨q, w⟩
      · have y3 : y 3 = 2 := by
          by_contra q3
          have : y 3 = 0 := by clear * - v2 v3 v4 v5 v6 t3 g3 e3 q3; omega
          have b : y 4 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0 := by clear * - v2 v3 v4 v5 v6 this; omega
          rw [this, b.1, b.2.1, b.2.2.1, b.2.2.2] at w; norm_num at w
        have yy : y 4 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0 := rest_zero w (Or.inl y3)
        have zz : z 3 = -2 ∧ z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0 ∧ z 7 = 0 := by clear * - t3 t4 t5 t6 t7 yy y3; omega
        have p' : z 0 + z 1 + z 2 = 2 := by omega
        clear p w e3 e4 e5 e6 e7 g3
        have y0 : y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 0 ∧ z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 2 := by clear * - c cz t0 t1 v1 e0 e1 e2 g0 g1 g2 q p'; omega
        refine fin 5 rfl (fun i => ?_) fun i => ?_ <;> fin_cases i <;> simp [topY, topZ, y3, zz, yy, y0]
      · have zz : z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0 ∧ z 7 = 0 := by clear * - t3 t4 t5 t6 t7 w; omega
        have p' : z 0 + z 1 + z 2 = -4 := by
          rcases p with ⟨p, r⟩ | ⟨p, r⟩
          · exfalso; rw [zz.1, zz.2.1, zz.2.2.1, zz.2.2.2.1, zz.2.2.2.2] at r; norm_num at r
          · exact p
        clear p e3 e4 e5 e6 e7 g3
        have y0 : y 0 = -2 ∧ y 1 = 0 ∧ y 2 = -2 ∧ z 0 = -2 ∧ z 1 = -2 ∧ z 2 = 0 := by clear * - c cz t0 t1 v1 e0 e1 e2 g0 g1 g2 q p'; omega
        refine fin 6 rfl (fun i => ?_) fun i => ?_ <;> fin_cases i <;> simp [topY, topZ, w, zz, y0]

/-- **The second field is then forced.** -/
theorem tops_second {x y z : V8} (hx : x = topX 0 ∨ x = topX 2 ∨ x = topX 5) (hy : Matter y) (hz : Matter z) (s : Flat (x + y + z))
    (h : ∀ k, k ≠ 7 → ip (simple k) x = 0 → ip (simple k) y ≠ -4) : ∃ k, x = topX k ∧ y = topY k ∧ z = topZ k := by
  rcases hx with hx | hx | hx
  · exact second_0 hx hy hz s h
  · exact second_1 hx hy hz s h
  · exact second_2 hx hy hz s h

theorem two_zero (K : KeptTen S) (base : ∀ k, S (topX k) (topY k) (topZ k) = 0) {x : V8} (tx : x = topX 0 ∨ x = topX 2 ∨ x = topX 5) :
    ∀ n : ℕ, ∀ y z, Matter y → Matter z → Flat (x + y + z) → 44 - height y < n → S x y z = 0 := by
  have hx : Matter x := by rcases tx with rfl | rfl | rfl <;> exact (top_matter _).1
  intro n
  induction n with
  | zero => intro y z hy _ _ h; have := height_le hy.1; omega
  | succ n ih =>
    intro y z hy hz s h
    by_cases c : ∀ k, k ≠ 7 → ip (simple k) x = 0 → ip (simple k) y ≠ -4
    · obtain ⟨k, rfl, rfl, rfl⟩ := tops_second tx hy hz s c
      exact base k
    · push Not at c
      obtain ⟨k, k7, k0, k1⟩ := c
      refine raise_two K (simple_small k k7) hx hy hz s k0 k1 fun z' hz' s' => ih _ _ (step (simple_gauge k) hy k1) hz' (s' ▸ s) ?_
      rw [height_simple]; push_cast at h; omega

theorem one_zero (K : KeptTen S) (base : ∀ k, S (topX k) (topY k) (topZ k) = 0) : ∀ n : ℕ, ∀ x y z, Matter x → Matter y → Matter z → Flat (x + y + z) → 44 - height x < n → S x y z = 0 := by
  intro n
  induction n with
  | zero => intro x y z hx _ _ _ h; have := height_le hx.1; omega
  | succ n ih =>
    intro x y z hx hy hz s h
    by_cases c : ∀ k, k ≠ 7 → ip (simple k) x ≠ -4
    · exact two_zero K base (tops_first hx c) ((44 - height y).toNat + 1) y z hy hz s (by push_cast; omega)
    · push Not at c
      obtain ⟨k, k7, k1⟩ := c
      refine raise_one K (simple_small k k7) hx hy hz s k1 fun y' z' hy' hz' s' => ih _ _ _ (step (simple_gauge k) hx k1) hy' hz' (s' ▸ s) ?_
      rw [height_simple]; push_cast at h; omega

/-- **A coupling of `SU(3) × SO(10)` that is zero at the seven ends is zero.** -/
theorem seven_zero (K : KeptTen S) (base : ∀ k, S (topX k) (topY k) (topZ k) = 0) {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) : S x y z = 0 := by
  by_cases s : Flat (x + y + z)
  · exact one_zero K base ((44 - height x).toNat + 1) x y z hx hy hz s (by push_cast; omega)
  · exact K.charge x y z hx hy hz s

/-! ## 3. The seven couplings -/

/-- What carries two singlets to two fields of the `10`, so that three singlets add up to zero. -/
def up₁ : V8 := ![2, 2, 2, 2, 0, 0, 0, 0]
def up₂ : V8 := ![2, 2, 2, -2, 0, 0, 0, 0]

theorem lat_up : Lat up₁ ∧ Lat up₂ := ⟨⟨by decide, by decide⟩, by decide, by decide⟩

/-- **The coupling of three singlets**: the one of `E₈`, with the first two carried to the `10`. -/
def singlets (x y z : V8) : ℂ := if kind x = -4 ∧ kind y = -4 ∧ kind z = -4 then sgn x up₁ * sgn y up₂ * coupling (x + up₁) (y + up₂) z else 0

/-- The seven couplings: the one of `E₈` cut by the kinds of the first two fields, and the three singlets. -/
def basis (k : Fin 7) (x y z : V8) : ℂ := if k = 6 then singlets x y z else if kind x = kind (topX k) ∧ kind y = kind (topY k) then coupling x y z else 0

theorem singlet_coords {x : V8} (hx : Matter x) (k : kind x = -4) : x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 := by
  rcases shape_of hx with e | ⟨e, n⟩
  · have := e 0; have := e 1; have := e 2; unfold kind at k; omega
  · rcases few hx e n with ⟨q, -⟩ | ⟨-, q⟩
    · omega
    · exact q

theorem up_matter₁ {x : V8} (hx : Matter x) (k : kind x = -4) : Matter (x + up₁) ∧ Matter (x + up₂) := by
  obtain ⟨h3, h4, h5, h6, h7⟩ := singlet_coords hx k
  have n := hx.norm
  rw [ip_expand, h3, h4, h5, h6, h7] at n
  have c := matter_cases hx
  unfold kind at k
  refine ⟨matter_of ((root_iff _).2 ⟨lat_add hx.lat lat_up.1, ?_⟩) ?_, matter_of ((root_iff _).2 ⟨lat_add hx.lat lat_up.2, ?_⟩) ?_⟩
  · rw [ip_expand]; simp [up₁, h3, h4, h5, h6, h7]; linear_combination n + 4 * k
  · simp [up₁]; omega
  · rw [ip_expand]; simp [up₂, h3, h4, h5, h6, h7]; linear_combination n + 4 * k
  · simp [up₂]; omega

/-- A root of `SO(10)` moves no singlet. -/
theorem singlet_still {r x : V8} (hr : small r) (hx : Matter x) (k : kind x = -4) (h : r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 0) : ¬ Matter (x + r) := fun m => by
  have e := (step_iff hr.1 hx).1 m
  obtain ⟨h3, h4, h5, h6, h7⟩ := singlet_coords hx k
  rw [ip_expand, h.1, h.2.1, h.2.2, h3, h4, h5, h6, h7] at e
  norm_num at e

theorem singlets_kept : KeptTen singlets := by
  constructor
  · intro x y z hx hy hz h
    unfold singlets
    split_ifs with k
    · rw [coupling, if_neg, mul_zero]
      intro s
      have a : ∀ i, x i + up₁ i + (y i + up₂ i) + z i = 0 := fun i => congrFun s i
      have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4; have a5 := a 5; have a6 := a 6; have a7 := a 7
      simp [up₁, up₂] at a0 a1 a2 a3 a4 a5 a6 a7
      refine h ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply] <;> omega
    · rfl
  · intro r hr x y z hx hy hz
    have kr : ∀ w, kind (w + r) = kind w := kind_step hr
    unfold turned singlets
    simp only [kr]
    by_cases k : kind x = -4 ∧ kind y = -4 ∧ kind z = -4
    swap
    · simp [k]
    simp only [if_pos k]
    obtain ⟨kx, ky, kz⟩ := k
    rcases small_cases hr with c | c
    · rw [if_neg (singlet_still hr hx kx c), if_neg (singlet_still hr hy ky c), if_neg (singlet_still hr hz kz c)]; ring
    · have g := coupling_kept.turn r hr.1 (x + up₁) (y + up₂) z (up_matter₁ hx kx).1 (up_matter₁ hy ky).2 hz
      have i1 : ip r up₁ = 0 := by rw [ip_expand]; simp [up₁, c]; linarith [c.2.2.2.2.2]
      have i2 : ip r up₂ = 0 := by rw [ip_expand]; simp [up₂, c]; linarith [c.2.2.2.2.2]
      have m1 : Matter (x + up₁ + r) ↔ Matter (x + r) := by rw [step_iff hr.1 (up_matter₁ hx kx).1, step_iff hr.1 hx, ip_add_right, i1, add_zero]
      have m2 : Matter (y + up₂ + r) ↔ Matter (y + r) := by rw [step_iff hr.1 (up_matter₁ hy ky).2, step_iff hr.1 hy, ip_add_right, i2, add_zero]
      have lr := hr.1.lat
      have e1 := sgn_even lr lat_up.1 i1
      have e2 := sgn_even lr lat_up.2 i2
      unfold turned at g
      simp only [m1, m2, sgn_add_right lr hx.lat lat_up.1, sgn_add_right lr hy.lat lat_up.2] at g
      simp only [sgn_add_left hx.lat lr lat_up.1, sgn_add_left hy.lat lr lat_up.2, add_right_comm x r up₁, add_right_comm y r up₂, e1, e2] at g ⊢
      split_ifs at g ⊢ <;> first | linear_combination (sgn x up₁ * sgn y up₂) * g | (exfalso; tauto)

theorem cut_kept (a b : ℤ) : KeptTen fun x y z => if kind x = a ∧ kind y = b then coupling x y z else 0 := by
  constructor
  · intro x y z hx hy hz h
    have := (Kept.ten coupling_kept).charge x y z hx hy hz h
    simp [this]
  · intro r hr x y z hx hy hz
    have kr : ∀ w, kind (w + r) = kind w := kind_step hr
    have g := coupling_kept.turn r hr.1 x y z hx hy hz
    unfold turned at g ⊢
    simp only [kr]
    by_cases k : kind x = a ∧ kind y = b
    · simpa only [if_pos k] using g
    · simp [k]

theorem basis_kept (k : Fin 7) : KeptTen (basis k) := by
  by_cases h : k = 6
  · subst h
    have : basis 6 = singlets := by funext x y z; simp [basis]
    rw [this]; exact singlets_kept
  · have : basis k = fun x y z => if kind x = kind (topX k) ∧ kind y = kind (topY k) then coupling x y z else 0 := by funext x y z; simp [basis, h]
    rw [this]; exact cut_kept _ _

/-- At the seven ends the seven couplings are `±1` each at its own, and zero at the others. -/
theorem basis_top (k l : Fin 7) : (k ≠ l → basis k (topX l) (topY l) (topZ l) = 0) ∧ basis k (topX k) (topY k) (topZ k) ≠ 0 := by
  have kk : ∀ k l : Fin 7, k ≠ 6 → k ≠ l → (kind (topX l) = kind (topX k) ∧ kind (topY l) = kind (topY k)) → False := by decide
  have ks : ∀ l : Fin 7, l ≠ 6 → ¬ (kind (topX l) = -4 ∧ kind (topY l) = -4 ∧ kind (topZ l) = -4) := by decide
  have z0 : ∀ k : Fin 7, k ≠ 6 → topX k + topY k + topZ k = 0 := by decide
  constructor
  · intro h
    unfold basis
    by_cases h6 : k = 6
    · subst h6; rw [if_pos rfl, singlets, if_neg (ks l (Ne.symm h))]
    · rw [if_neg h6, if_neg (kk k l h6 h)]
  · unfold basis
    by_cases h6 : k = 6
    · subst h6
      rw [if_pos rfl, singlets, if_pos (by decide), coupling, if_pos (by decide)]
      exact mul_ne_zero (mul_ne_zero (sgn_ne _ _) (sgn_ne _ _)) (sgn_ne _ _)
    · rw [if_neg h6, if_pos ⟨rfl, rfl⟩, coupling, if_pos (z0 k h6)]
      exact sgn_ne _ _

/-- A sum of kept couplings is kept. -/
theorem sum_kept {ι : Type} (s : Finset ι) {B : ι → V8 → V8 → V8 → ℂ} (hB : ∀ k, KeptTen (B k)) (c : ι → ℂ) : KeptTen fun x y z => ∑ k ∈ s, c k * B k x y z := by
  constructor
  · intro x y z hx hy hz h
    exact sum_eq_zero fun k _ => by rw [(hB k).charge x y z hx hy hz h, mul_zero]
  · intro r hr x y z hx hy hz
    have e : turned (fun x y z => ∑ k ∈ s, c k * B k x y z) r x y z = ∑ k ∈ s, c k * turned (B k) r x y z := by
      unfold turned
      simp only [mul_add, sum_add_distrib]
      congr 1
      · congr 1
        · split_ifs
          · rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
          · simp
        · split_ifs
          · rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
          · simp
      · split_ifs
        · rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        · simp
    rw [e]
    exact sum_eq_zero fun k _ => by rw [(hB k).turn r hr x y z hx hy hz, mul_zero]

/-- **Seven numbers.** A coupling of three matter fields is kept by `SU(3) × SO(10)` exactly if it is a sum of the seven, and its seven numbers are its own. -/
theorem seven_couplings (T : V8 → V8 → V8 → ℂ) : KeptTen T ↔ ∃! c : Fin 7 → ℂ, ∀ x y z, Matter x → Matter y → Matter z → T x y z = ∑ k, c k * basis k x y z := by
  have at_top : ∀ (c : Fin 7 → ℂ) l, ∑ k, c k * basis k (topX l) (topY l) (topZ l) = c l * basis l (topX l) (topY l) (topZ l) := fun c l =>
    sum_eq_single l (fun k _ h => by rw [(basis_top k l).1 h, mul_zero]) fun h => absurd (mem_univ l) h
  constructor
  · intro K
    let c : Fin 7 → ℂ := fun l => T (topX l) (topY l) (topZ l) / basis l (topX l) (topY l) (topZ l)
    have B := sum_kept univ basis_kept c
    have K' : KeptTen fun x y z => T x y z - ∑ k, c k * basis k x y z := by
      refine ⟨fun x y z hx hy hz h => ?_, fun r hr x y z hx hy hz => ?_⟩
      · rw [K.charge x y z hx hy hz h, B.charge x y z hx hy hz h, sub_zero]
      · have a := K.turn r hr x y z hx hy hz
        have b := B.turn r hr x y z hx hy hz
        unfold turned at a b ⊢
        split_ifs at a b ⊢ <;> linear_combination a - b
    refine ⟨c, fun x y z hx hy hz => sub_eq_zero.1 (seven_zero K' (fun l => ?_) hx hy hz), fun c' h => funext fun l => ?_⟩
    · show T (topX l) (topY l) (topZ l) - ∑ k, c k * basis k (topX l) (topY l) (topZ l) = 0
      rw [at_top, div_mul_cancel₀ _ (basis_top l l).2, sub_self]
    · obtain ⟨hx, hy, hz⟩ := top_matter l
      have := h _ _ _ hx hy hz
      rw [at_top] at this
      exact ((div_eq_iff (basis_top l l).2).2 this).symm
  · rintro ⟨c, h, -⟩
    have B := sum_kept univ basis_kept c
    refine ⟨fun x y z hx hy hz n => by rw [h x y z hx hy hz]; exact B.charge x y z hx hy hz n, fun r hr x y z hx hy hz => ?_⟩
    have b := B.turn r hr x y z hx hy hz
    unfold turned at b ⊢
    split_ifs at b ⊢ with c1 c2 c3 c3 c2 c3 c3 <;> simp only [h _ _ _, *]

/-- The one coupling of `E₈` is the six with one number, and no singlets. -/
theorem e8_is_six {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) : coupling x y z = ∑ k : Fin 7, (if k = 6 then 0 else 1) * basis k x y z := by
  have K := sum_kept univ basis_kept fun k : Fin 7 => if k = 6 then (0 : ℂ) else 1
  have K' : KeptTen fun x y z => coupling x y z - ∑ k : Fin 7, (if k = 6 then (0 : ℂ) else 1) * basis k x y z := by
    have C := Kept.ten coupling_kept
    refine ⟨fun x y z hx hy hz h => ?_, fun r hr x y z hx hy hz => ?_⟩
    · rw [C.charge x y z hx hy hz h, K.charge x y z hx hy hz h, sub_zero]
    · have a := C.turn r hr x y z hx hy hz
      have b := K.turn r hr x y z hx hy hz
      unfold turned at a b ⊢
      split_ifs at a b ⊢ <;> linear_combination a - b
  refine sub_eq_zero.1 (seven_zero K' (fun l => ?_) hx hy hz)
  show coupling (topX l) (topY l) (topZ l) - ∑ k : Fin 7, (if k = 6 then (0 : ℂ) else 1) * basis k (topX l) (topY l) (topZ l) = 0
  rw [sum_eq_single l (fun k _ h => by rw [(basis_top k l).1 h, mul_zero]) fun h => absurd (mem_univ l) h]
  by_cases h6 : l = 6
  · subst h6
    rw [if_pos rfl, zero_mul, sub_zero, coupling, if_neg (by decide)]
  · rw [if_neg h6, one_mul, basis, if_neg h6, if_pos ⟨rfl, rfl⟩, sub_self]

/-- On fields of the kinds of `k`, not the singlets, a sum of the seven is `c k` times the coupling of `E₈`. -/
theorem sum_on_kind (c : Fin 7 → ℂ) {k : Fin 7} (h6 : k ≠ 6) {x y : V8} (h : kind x = kind (topX k) ∧ kind y = kind (topY k)) (z : V8) : ∑ l, c l * basis l x y z = c k * coupling x y z := by
  have kk : ∀ k l : Fin 7, k ≠ 6 → l ≠ 6 → l ≠ k → (kind (topX k) = kind (topX l) ∧ kind (topY k) = kind (topY l)) → False := by decide
  have ks : ∀ k : Fin 7, k ≠ 6 → ¬ (kind (topX k) = -4 ∧ kind (topY k) = -4) := by decide
  rw [sum_eq_single k (fun l _ hl => ?_) fun q => absurd (mem_univ k) q]
  · rw [basis, if_neg h6, if_pos h]
  · by_cases l6 : l = 6
    · subst l6
      rw [basis, if_pos rfl, singlets, if_neg (fun q => ks k h6 ⟨h.1 ▸ q.1, h.2 ▸ q.2.1⟩), mul_zero]
    · rw [basis, if_neg l6, if_neg (fun q => kk k l h6 l6 hl ⟨h.1 ▸ q.1, h.2 ▸ q.2⟩), mul_zero]

/-- **Three numbers for one kind of matter field**: if the coupling is the same when its three places go round, as it is for three copies of one field, then the three numbers of `16·16·10` are one, and so are the three of `10·10·1`. -/
theorem symmetric_three {T : V8 → V8 → V8 → ℂ} (K : KeptTen T) (round : ∀ x y z, Matter x → Matter y → Matter z → T y z x = T x y z) :
    ∃! c : Fin 3 → ℂ, ∀ x y z, Matter x → Matter y → Matter z → T x y z = ∑ k, c (![0, 0, 0, 1, 1, 1, 2] k) * basis k x y z := by
  obtain ⟨c, hc, uc⟩ := (seven_couplings T).1 K
  have one : ∀ k l : Fin 7, k ≠ 6 → l ≠ 6 → kind (topY k) = kind (topX l) → kind (topZ k) = kind (topY l) → c l = c k := by
    intro k l hk hl h1 h2
    obtain ⟨hx, hy, hz⟩ := top_matter k
    have e := round _ _ _ hx hy hz
    rw [hc _ _ _ hy hz hx, hc _ _ _ hx hy hz, sum_on_kind c hl ⟨h1, h2⟩, sum_on_kind c hk ⟨rfl, rfl⟩, coupling_turn hx hy hz] at e
    have n : coupling (topX k) (topY k) (topZ k) ≠ 0 := by
      have z0 : ∀ k : Fin 7, k ≠ 6 → topX k + topY k + topZ k = 0 := by decide
      rw [coupling, if_pos (z0 k hk)]; exact sgn_ne _ _
    exact mul_right_cancel₀ n e
  have c1 := one 0 1 (by decide) (by decide) (by decide) (by decide)
  have c2 := one 1 2 (by decide) (by decide) (by decide) (by decide)
  have c4 := one 3 4 (by decide) (by decide) (by decide) (by decide)
  have c5 := one 4 5 (by decide) (by decide) (by decide) (by decide)
  refine ⟨![c 0, c 3, c 6], fun x y z hx hy hz => ?_, fun d hd => ?_⟩
  · rw [hc x y z hx hy hz]
    refine sum_congr rfl fun k _ => congrArg (· * _) ?_
    fin_cases k
    · rfl
    · exact c1
    · exact c2.trans c1
    · rfl
    · exact c4
    · exact c5.trans c4
    · rfl
  · have := uc (fun k => d (![0, 0, 0, 1, 1, 1, 2] k)) hd
    funext i
    fin_cases i
    · exact congrFun this 0
    · exact congrFun this 3
    · exact congrFun this 6

end RH.FourColours
