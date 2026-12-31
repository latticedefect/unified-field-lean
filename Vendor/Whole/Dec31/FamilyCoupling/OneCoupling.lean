import Vendor.Whole.Dec31.FamilyCoupling.Moves

/-!
# The three families have one coupling

A coupling of three matter fields is a number `T x y z` for every three of the 81 matter roots. The group `SU(3) × E₆` keeps it (`Kept`) if every charge of `x + y + z` with a coupling is zero, and if for every gauge root `r` the three terms
`ε(r, x) T(x + r, y, z) + ε(r, y) T(x, y + r, z) + ε(r, z) T(x, y, z + r)` cancel: this is how a step operator of the Lie algebra acts on it.

* `coupling x y z`: the sign `ε(x, y)` of `E₈` if `x + y + z = 0`, and 0 otherwise: the bracket of `E₈` on three matter fields. **`coupling_kept`**: it is kept.
* **`one_coupling`**: a coupling is kept exactly if it is one number times this one. The number is free, and there is nothing else to choose.
* `coupling_swap`, `coupling_turn`: it changes its sign when two fields are exchanged. **`one_of_each`**: it needs one field of each family.

**How it goes.** Take a kept coupling that is zero on the highest triple `x₀, y₀`. A simple root that raises `x` ties the triple to one with a higher `x`, so it is zero as soon as those are (`raise_first`); with `x = x₀` the simple roots at right angles
to `x₀` do the same for `y` (`raise_second`). The heights are bounded. So it is zero.

The statement for this split, with signed reflections in the place of the Lie algebra, is in Emad Mostaque's `Reflection/` (https://github.com/emad-ii/physics), by enumeration; the proof here is a different one, on the tree's roots. With the families
left out it is Cartan's cubic form of `E₆` with its 45 terms, `270 = 45 · 6`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FamilyCoupling

open Finset RH.GluedGenus RH.ThesisCh8

open Classical in
/-- What the step operator of `r` does to a coupling. -/
def turned (T : V8 → V8 → V8 → ℂ) (r x y z : V8) : ℂ :=
  (if Matter (x + r) then sgn r x * T (x + r) y z else 0) + (if Matter (y + r) then sgn r y * T x (y + r) z else 0) + (if Matter (z + r) then sgn r z * T x y (z + r) else 0)

/-- **A coupling that `SU(3) × E₆` keeps.** -/
structure Kept (T : V8 → V8 → V8 → ℂ) : Prop where
  charge : ∀ x y z, Matter x → Matter y → Matter z → ∀ i, ((x i + y i + z i : ℤ) : ℂ) * T x y z = 0
  turn : ∀ r, Gauge r → ∀ x y z, Matter x → Matter y → Matter z → turned T r x y z = 0

open Classical in
/-- The bracket of `E₈` on three matter fields. -/
def coupling (x y z : V8) : ℂ := if x + y + z = 0 then sgn x y else 0

theorem ip_sum {r x y z : V8} (h : x + y + z = 0) : ip r x + ip r y + ip r z = 0 := by
  rw [← ip_add_right, ← ip_add_right, h]; simp [ip]

theorem kept_zero {T : V8 → V8 → V8 → ℂ} (K : Kept T) {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) (h : x + y + z ≠ 0) : T x y z = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact (mul_eq_zero.1 (K.charge x y z hx hy hz i)).resolve_left (by exact_mod_cast hi)

variable {S : V8 → V8 → V8 → ℂ}

theorem raise_first (K : Kept S) {r x y z : V8} (hr : Gauge r) (hx : Matter x) (hy : Matter y) (hz : Matter z) (s : x + y + z = 0) (h : ip r x = -4)
    (H : ∀ y' z', Matter y' → Matter z' → x + r + y' + z' = 0 → S (x + r) y' z' = 0) : S x y z = 0 := by
  have e := ip_sum (r := r) s
  have hx' := step hr hx h
  rcases val hr hy with a | a | a <;> rcases val hr hz with b | b | b <;> try omega
  · -- `z` gives
    have hz' : Matter (z + -r) := step hr.neg hz (by rw [ip_neg_left, b])
    have t := K.turn r hr x y (z + -r) hx hy hz'
    have n : ¬ Matter (y + r) := fun c => by have := (step_iff hr hy).1 c; omega
    rw [turned, if_pos hx', if_neg n, H _ _ hy hz' (by rw [← s]; abel), neg_add_cancel_right, if_pos hz, mul_zero, add_zero, zero_add] at t
    exact (mul_eq_zero.1 t).resolve_left (sgn_ne _ _)
  · have hy' : Matter (y + -r) := step hr.neg hy (by rw [ip_neg_left, a])
    have t := K.turn r hr x (y + -r) z hx hy' hz
    have n : ¬ Matter (z + r) := fun c => by have := (step_iff hr hz).1 c; omega
    rw [turned, if_pos hx', if_neg n, H _ _ hy' hz (by rw [← s]; abel), neg_add_cancel_right, if_pos hy, mul_zero, add_zero, zero_add] at t
    exact (mul_eq_zero.1 t).resolve_left (sgn_ne _ _)

theorem raise_second (K : Kept S) {r x y z : V8} (hr : Gauge r) (hx : Matter x) (hy : Matter y) (hz : Matter z) (s : x + y + z = 0) (h0 : ip r x = 0) (h : ip r y = -4)
    (H : ∀ z', Matter z' → x + (y + r) + z' = 0 → S x (y + r) z' = 0) : S x y z = 0 := by
  have e := ip_sum (r := r) s
  have hy' := step hr hy h
  have hz' : Matter (z + -r) := step hr.neg hz (by rw [ip_neg_left]; omega)
  have t := K.turn r hr x y (z + -r) hx hy hz'
  have n : ¬ Matter (x + r) := fun c => by have := (step_iff hr hx).1 c; omega
  rw [turned, if_neg n, if_pos hy', H _ hz' (by rw [← s]; abel), neg_add_cancel_right, if_pos hz, mul_zero, zero_add, zero_add] at t
  exact (mul_eq_zero.1 t).resolve_left (sgn_ne _ _)

theorem matter_x₀ : Matter x₀ := matter_of (root_of (by decide) (by decide) (by decide)) (by decide)
theorem matter_y₀ : Matter y₀ := matter_of (root_of (by decide) (by decide) (by decide)) (by decide)

/-- The third root of the highest triple. -/
def z₀ : V8 := ![-2, -2, 0, 0, 0, 0, 0, 0]
theorem matter_z₀ : Matter z₀ := matter_of (root_of (by decide) (by decide) (by decide)) (by decide)
theorem sum₀ : x₀ + y₀ + z₀ = 0 := by decide

theorem meet {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) (s : x + y + z = 0) : ip x y = -4 := by
  have a := ip_sum (r := x) s; have b := ip_sum (r := y) s; have c := ip_sum (r := z) s
  rw [hx.norm] at a; rw [hy.norm] at b; rw [hz.norm] at c
  rw [ip_comm y x] at b; rw [ip_comm z x, ip_comm z y] at c
  omega

theorem second_zero (K : Kept S) (base : S x₀ y₀ z₀ = 0) : ∀ n : ℕ, ∀ y z, Matter y → Matter z → x₀ + y + z = 0 → 44 - height y < n → S x₀ y z = 0 := by
  intro n
  induction n with
  | zero => intro y z hy _ _ h; have := height_le hy.1; omega
  | succ n ih =>
    intro y z hy hz s h
    by_cases c : ∀ k, ip (simple k) x₀ = 0 → ip (simple k) y ≠ -4
    · have e := top_second hy (meet matter_x₀ hy hz s) c
      subst e
      have : z = z₀ := by have := s.trans sum₀.symm; exact add_left_cancel this
      rw [this]; exact base
    · push Not at c
      obtain ⟨k, k0, k1⟩ := c
      refine raise_second K (simple_gauge k) matter_x₀ hy hz s k0 k1 fun z' hz' s' => ih _ _ (step (simple_gauge k) hy k1) hz' s' ?_
      rw [height_simple]; push_cast at h; omega

theorem first_zero (K : Kept S) (base : S x₀ y₀ z₀ = 0) : ∀ n : ℕ, ∀ x y z, Matter x → Matter y → Matter z → x + y + z = 0 → 44 - height x < n → S x y z = 0 := by
  intro n
  induction n with
  | zero => intro x y z hx _ _ _ h; have := height_le hx.1; omega
  | succ n ih =>
    intro x y z hx hy hz s h
    by_cases c : ∀ k, ip (simple k) x ≠ -4
    · have e := top_first hx c
      subst e
      exact second_zero K base ((44 - height y).toNat + 1) y z hy hz s (by push_cast; omega)
    · push Not at c
      obtain ⟨k, k1⟩ := c
      refine raise_first K (simple_gauge k) hx hy hz s k1 fun y' z' hy' hz' s' => ih _ _ _ (step (simple_gauge k) hx k1) hy' hz' s' ?_
      rw [height_simple]; push_cast at h; omega

/-- **A kept coupling that is zero on the highest triple is zero.** -/
theorem all_zero (K : Kept S) (base : S x₀ y₀ z₀ = 0) {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) : S x y z = 0 := by
  by_cases s : x + y + z = 0
  · exact first_zero K base ((44 - height x).toNat + 1) x y z hx hy hz s (by push_cast; omega)
  · exact kept_zero K hx hy hz s

/-- **The bracket of `E₈` is kept.** -/
theorem coupling_kept : Kept coupling := by
  constructor
  · intro x y z _ _ _ i
    unfold coupling
    split_ifs with h
    · have := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      rw [this]; simp
    · simp
  · intro r hr x y z hx hy hz
    by_cases s : x + y + z + r = 0
    · have e : ip r x + ip r y + ip r z = -8 := by
        have : ip r (x + y + z + r) = 0 := by rw [s]; simp [ip]
        rw [ip_add_right, ip_add_right, ip_add_right, hr.norm] at this; omega
      have c1 : x + r + y + z = 0 := by rw [← s]; abel
      have c2 : x + (y + r) + z = 0 := by rw [← s]; abel
      have c3 : x + y + (z + r) = 0 := by rw [← s]; abel
      have ez : z = -(x + y + r) := by rw [eq_neg_iff_add_eq_zero, ← s]; abel
      have zs : sgn r z = -(sgn r x * sgn r y) := by
        rw [ez, sgn_neg_right hr.lat (lat_add (lat_add hx.lat hy.lat) hr.lat), sgn_add_right hr.lat (lat_add hx.lat hy.lat) hr.lat, sgn_add_right hr.lat hx.lat hy.lat, sgn_self hr.norm]; ring
      have l := sgn_add_left hx.lat hr.lat hy.lat
      have q := sgn_add_right hx.lat hy.lat hr.lat
      have rs := sgn_sq r x
      simp only [turned, coupling, if_pos c1, if_pos c2, if_pos c3, step_iff hr hx, step_iff hr hy, step_iff hr hz]
      rcases val hr hx with a | a | a <;> rcases val hr hy with b | b | b <;> rcases val hr hz with c | c | c <;> try omega
      · have k := sgn_skew hr.lat hx.lat a
        rw [if_pos a, if_pos b, if_neg (by omega), l, q]; linear_combination (sgn x y * sgn r y) * k
      · rw [if_pos a, if_neg (by omega), if_pos c, l, zs]; ring
      · have k := sgn_even hr.lat hx.lat a
        rw [if_neg (by omega), if_pos b, if_pos c, q, zs]; linear_combination -(sgn r y * sgn x y) * k
    · have c1 : ¬ x + r + y + z = 0 := fun h => s (by rw [← h]; abel)
      have c2 : ¬ x + (y + r) + z = 0 := fun h => s (by rw [← h]; abel)
      have c3 : ¬ x + y + (z + r) = 0 := fun h => s (by rw [← h]; abel)
      simp [turned, coupling, c1, c2, c3]

theorem coupling_top : coupling x₀ y₀ z₀ = sgn x₀ y₀ := if_pos sum₀

/-- **The three families have one coupling**: what `SU(3) × E₆` keeps is one number times the bracket of `E₈`. -/
theorem one_coupling (T : V8 → V8 → V8 → ℂ) : Kept T ↔ ∃! s : ℂ, ∀ x y z, Matter x → Matter y → Matter z → T x y z = s * coupling x y z := by
  constructor
  · intro K
    set s := T x₀ y₀ z₀ * sgn x₀ y₀ with hs
    have K' : Kept fun x y z => T x y z - s * coupling x y z := by
      refine ⟨fun x y z hx hy hz i => ?_, fun r hr x y z hx hy hz => ?_⟩
      · linear_combination K.charge x y z hx hy hz i - s * coupling_kept.charge x y z hx hy hz i
      · have a := K.turn r hr x y z hx hy hz
        have b := coupling_kept.turn r hr x y z hx hy hz
        unfold turned at a b ⊢
        split_ifs at a b ⊢ <;> linear_combination a - s * b
    have base : T x₀ y₀ z₀ - s * coupling x₀ y₀ z₀ = 0 := by rw [coupling_top, hs]; linear_combination -T x₀ y₀ z₀ * sgn_sq x₀ y₀
    refine ⟨s, fun x y z hx hy hz => sub_eq_zero.1 (all_zero K' base hx hy hz), fun s' h => ?_⟩
    have := h x₀ y₀ z₀ matter_x₀ matter_y₀ matter_z₀
    rw [coupling_top] at this
    rw [hs, this]; linear_combination -s' * sgn_sq x₀ y₀
  · rintro ⟨s, h, -⟩
    refine ⟨fun x y z hx hy hz i => ?_, fun r hr x y z hx hy hz => ?_⟩
    · rw [h x y z hx hy hz]; linear_combination s * coupling_kept.charge x y z hx hy hz i
    · have b := coupling_kept.turn r hr x y z hx hy hz
      unfold turned at b ⊢
      split_ifs at b ⊢ with c1 c2 c3 c3 c2 c3 c3 <;> simp only [h _ _ _, *] <;> linear_combination s * b

/-- The coupling changes its sign when two fields are exchanged. -/
theorem coupling_swap {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) : coupling y x z = -coupling x y z := by
  unfold coupling
  by_cases s : x + y + z = 0
  · rw [if_pos s, if_pos (by rw [← s]; abel), sgn_skew hx.lat hy.lat (meet hx hy hz s), neg_neg]
  · rw [if_neg s, if_neg fun c => s (by rw [← c]; abel), neg_zero]

/-- And it keeps it when the three go round. -/
theorem coupling_turn {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) : coupling y z x = coupling x y z := by
  unfold coupling
  by_cases s : x + y + z = 0
  · have e : z = -(x + y) := by rw [eq_neg_iff_add_eq_zero, ← s]; abel
    rw [if_pos s, if_pos (by rw [← s]; abel), e, sgn_neg_right hy.lat (lat_add hx.lat hy.lat), sgn_add_right hy.lat hx.lat hy.lat, sgn_self hy.norm, sgn_skew hx.lat hy.lat (meet hx hy hz s)]; ring
  · rw [if_neg s, if_neg fun c => s (by rw [← c]; abel)]

/-- **One field of each family**: three matter roots that add up to nothing are of three different families. -/
theorem one_of_each {x y z : V8} {a b c : Fin 3} (ha : fam a x) (hb : fam b y) (hc : fam c z) (s : x + y + z = 0) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have s0 := congrFun s 0; have s1 := congrFun s 1; have s2 := congrFun s 2
  simp only [Pi.add_apply, Pi.zero_apply] at s0 s1 s2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [fam] at ha hb hc ⊢ <;> omega

end RH.FamilyCoupling
