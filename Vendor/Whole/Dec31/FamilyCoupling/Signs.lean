import Vendor.Whole.Dec30.ThesisCh8.Roots

/-!
# The signs of `E₈`

The bracket of two roots of `E₈` is `[e_x, e_y] = ε(x, y) e_{x+y}`, with a sign `ε` that is a character in each argument and has `ε(x, x) = (−1)^{x·x/2}`. The tree has the lattice (`InE8Dbl`), the 240 roots
(`e8RootsDbl`) and, for the eight units of the octonions, a sign rule of the same kind (`Generations.octSign`, not multiplicative). Here is the sign of `E₈`, on the tree's doubled coordinates.

* `form x y`: an integer form with `form x y + form y x = 4 x·y` and `form x x = 2 x·x`; on the lattice it is divisible by 16 (`form_dvd`), and `sgn x y = (−1)^{form/16}`.
* `sgn_add_left`, `sgn_add_right`, `sgn_self`, `sgn_skew`, `sgn_even`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FamilyCoupling

open Finset RH.GluedGenus

abbrev V8 := Fin 8 → ℤ

/-- The dot product of the doubled coordinates: four times the inner product of `E₈`. -/
def ip (x y : V8) : ℤ := ∑ i, x i * y i

theorem ip_expand (x y : V8) : ip x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7 := by
  rw [ip, Fin.sum_univ_eight]

/-- The tree's `E₈` lattice in doubled coordinates, `RH.GluedGenus.InE8Dbl`. -/
abbrev Lat (x : V8) : Prop := InE8Dbl x

theorem ip_comm (x y : V8) : ip x y = ip y x := sum_congr rfl fun i _ => mul_comm _ _
theorem ip_add_left (x y z : V8) : ip (x + y) z = ip x z + ip y z := by simp [ip, add_mul, sum_add_distrib]
theorem ip_add_right (x y z : V8) : ip x (y + z) = ip x y + ip x z := by simp [ip, mul_add, sum_add_distrib]
theorem ip_neg_left (x y : V8) : ip (-x) y = -ip x y := by simp [ip]
theorem ip_neg_right (x y : V8) : ip x (-y) = -ip x y := by simp [ip]

theorem lat_add {x y : V8} (hx : Lat x) (hy : Lat y) : Lat (x + y) := by
  refine ⟨fun i => ?_, ?_⟩
  · have := hx.1 i; have := hy.1 i; simp only [Pi.add_apply]; omega
  · have := hx.2; have := hy.2; simp only [Pi.add_apply, sum_add_distrib]; omega

theorem lat_neg {x : V8} (hx : Lat x) : Lat (-x) := by
  refine ⟨fun i => ?_, ?_⟩
  · have := hx.1 i; simp only [Pi.neg_apply]; omega
  · have := hx.2; simp only [Pi.neg_apply, sum_neg_distrib]; omega

/-- **The roots are the lattice vectors of doubled norm 8.** -/
theorem root_iff (x : V8) : x ∈ e8RootsDbl ↔ Lat x ∧ ip x x = 8 := by
  have sq : ip x x = ∑ i, x i ^ 2 := sum_congr rfl fun i _ => (pow_two _).symm
  rw [sq]
  constructor
  · intro h
    rcases mem_union.1 h with h | h <;> exact (mem_filter.1 h).2
  · rintro ⟨h, n⟩
    have b : ∀ i, x i ^ 2 ≤ 8 := fun i => n ▸ single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have b1 : ∀ i, x i ≤ 2 := fun i => by nlinarith [b i]
    have b2 : ∀ i, -2 ≤ x i := fun i => by nlinarith [b i]
    rcases Int.emod_two_eq_zero_or_one (x 0) with e | e
    · refine mem_union_left _ (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, h, n⟩)
      have := h.1 i; have := b1 i; have := b2 i; simp only [mem_insert, mem_singleton]; omega
    · refine mem_union_right _ (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, h, n⟩)
      have := h.1 i; have := b1 i; have := b2 i; simp only [mem_insert, mem_singleton]; omega

/-- The integer form behind the signs. -/
def form (x y : V8) : ℤ :=
  2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6 + x 7 * y 7) +
    2 * (x 1 * (y 2 + y 3 + y 4 + y 5 + y 6) + x 2 * (y 3 + y 4 + y 5 + y 6) + x 3 * (y 4 + y 5 + y 6) + x 4 * (y 5 + y 6) + x 5 * y 6) -
    2 * (y 1 * (x 2 + x 3 + x 4 + x 5 + x 6) + y 2 * (x 3 + x 4 + x 5 + x 6) + y 3 * (x 4 + x 5 + x 6) + y 4 * (x 5 + x 6) + y 5 * x 6) +
    (2 * x 0 + 8 * x 1 + 4 * x 2 - 4 * x 4 - 8 * x 5 - 12 * x 6) * y 7 - x 7 * (2 * y 0 + 8 * y 1 + 4 * y 2 - 4 * y 4 - 8 * y 5 - 12 * y 6)

theorem form_symm (x y : V8) : form x y + form y x = 4 * ip x y := by rw [ip_expand]; unfold form; ring
theorem form_self (x : V8) : form x x = 2 * ip x x := by rw [ip_expand]; unfold form; ring
theorem form_add_left (x y z : V8) : form (x + y) z = form x z + form y z := by simp only [form, Pi.add_apply]; ring
theorem form_add_right (x y z : V8) : form x (y + z) = form x y + form x z := by simp only [form, Pi.add_apply]; ring

/-- Coordinates of a lattice vector in a basis of roots. -/
theorem lat_coords {x : V8} (h : Lat x) : ∃ c : V8, x 0 = c 0 + 2 * c 1 - 2 * c 2 ∧ x 1 = -c 0 + 2 * c 1 + 2 * c 2 - 2 * c 3 ∧ x 2 = -c 0 + 2 * c 3 - 2 * c 4 ∧ x 3 = -c 0 + 2 * c 4 - 2 * c 5 ∧
    x 4 = -c 0 + 2 * c 5 - 2 * c 6 ∧ x 5 = -c 0 + 2 * c 6 - 2 * c 7 ∧ x 6 = -c 0 + 2 * c 7 ∧ x 7 = c 0 := by
  obtain ⟨p, s⟩ := h
  rw [Fin.sum_univ_eight] at s
  have p1 := p 1; have p2 := p 2; have p3 := p 3; have p4 := p 4; have p5 := p 5; have p6 := p 6; have p7 := p 7
  generalize x 0 = a0 at *; generalize x 1 = a1 at *; generalize x 2 = a2 at *; generalize x 3 = a3 at *
  generalize x 4 = a4 at *; generalize x 5 = a5 at *; generalize x 6 = a6 at *; generalize x 7 = a7 at *
  have e7 : ∃ c, 2 * c = a6 + a7 := ⟨(a6 + a7) / 2, by omega⟩
  have e6 : ∃ c, 2 * c = a5 + a6 + 2 * a7 := ⟨(a5 + a6 + 2 * a7) / 2, by omega⟩
  have e5 : ∃ c, 2 * c = a4 + a5 + a6 + 3 * a7 := ⟨(a4 + a5 + a6 + 3 * a7) / 2, by omega⟩
  have e4 : ∃ c, 2 * c = a3 + a4 + a5 + a6 + 4 * a7 := ⟨(a3 + a4 + a5 + a6 + 4 * a7) / 2, by omega⟩
  have e3 : ∃ c, 2 * c = a2 + a3 + a4 + a5 + a6 + 5 * a7 := ⟨(a2 + a3 + a4 + a5 + a6 + 5 * a7) / 2, by omega⟩
  have e2 : ∃ c, 4 * c = -a0 + a1 + a2 + a3 + a4 + a5 + a6 + 7 * a7 := ⟨(-a0 + a1 + a2 + a3 + a4 + a5 + a6 + 7 * a7) / 4, by omega⟩
  have e1 : ∃ c, 4 * c = a0 + a1 + a2 + a3 + a4 + a5 + a6 + 5 * a7 := ⟨(a0 + a1 + a2 + a3 + a4 + a5 + a6 + 5 * a7) / 4, by omega⟩
  clear p p1 p2 p3 p4 p5 p6 p7 s
  obtain ⟨c7, h7⟩ := e7; obtain ⟨c6, h6⟩ := e6; obtain ⟨c5, h5⟩ := e5; obtain ⟨c4, h4⟩ := e4; obtain ⟨c3, h3⟩ := e3; obtain ⟨c2, h2⟩ := e2; obtain ⟨c1, h1⟩ := e1
  refine ⟨![a7, c1, c2, c3, c4, c5, c6, c7], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show a0 = a7 + 2 * c1 - 2 * c2; linarith
  · show a1 = -a7 + 2 * c1 + 2 * c2 - 2 * c3; linarith
  · show a2 = -a7 + 2 * c3 - 2 * c4; linarith
  · show a3 = -a7 + 2 * c4 - 2 * c5; linarith
  · show a4 = -a7 + 2 * c5 - 2 * c6; linarith
  · show a5 = -a7 + 2 * c6 - 2 * c7; linarith
  · show a6 = -a7 + 2 * c7; linarith
  · rfl

theorem form_dvd {x y : V8} (hx : Lat x) (hy : Lat y) : (16 : ℤ) ∣ form x y := by
  obtain ⟨c, a0, a1, a2, a3, a4, a5, a6, a7⟩ := lat_coords hx
  obtain ⟨d, b0, b1, b2, b3, b4, b5, b6, b7⟩ := lat_coords hy
  refine ⟨c 0 * d 0 + c 1 * d 1 + c 2 * d 2 + c 3 * d 3 + c 4 * d 4 + c 5 * d 5 + c 6 * d 6 + c 7 * d 7 - c 2 * d 0 - c 3 * d 1 - c 3 * d 2 - c 4 * d 3 - c 5 * d 4 - c 6 * d 5 - c 7 * d 6, ?_⟩
  unfold form
  rw [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]
  ring

/-- **The sign of `E₈`.** -/
def sgn (x y : V8) : ℂ := (-1) ^ (form x y / 16)

theorem form_div {x y : V8} (hx : Lat x) (hy : Lat y) : 16 * (form x y / 16) = form x y := Int.mul_ediv_cancel' (form_dvd hx hy)

theorem neg_one_ne : (-1 : ℂ) ≠ 0 := by norm_num

theorem sgn_sq (x y : V8) : sgn x y * sgn x y = 1 := by
  rw [sgn, ← zpow_add₀ neg_one_ne]; exact Even.neg_one_zpow ⟨_, rfl⟩

theorem sgn_ne (x y : V8) : sgn x y ≠ 0 := zpow_ne_zero _ neg_one_ne

theorem sgn_add_left {x y z : V8} (hx : Lat x) (hy : Lat y) (hz : Lat z) : sgn (x + y) z = sgn x z * sgn y z := by
  have a := form_div (lat_add hx hy) hz; have b := form_div hx hz; have c := form_div hy hz
  rw [form_add_left] at a
  rw [sgn, sgn, sgn, ← zpow_add₀ neg_one_ne, form_add_left]; congr 1; omega

theorem sgn_add_right {x y z : V8} (hx : Lat x) (hy : Lat y) (hz : Lat z) : sgn x (y + z) = sgn x y * sgn x z := by
  have a := form_div hx (lat_add hy hz); have b := form_div hx hy; have c := form_div hx hz
  rw [form_add_right] at a
  rw [sgn, sgn, sgn, ← zpow_add₀ neg_one_ne, form_add_right]; congr 1; omega

theorem sgn_neg_right {x y : V8} (hx : Lat x) (hy : Lat y) : sgn x (-y) = sgn x y := by
  have h := sgn_add_right hx hy (lat_neg hy)
  have z : sgn x (y + -y) = 1 := by rw [add_neg_cancel, sgn, show form x 0 = 0 by simp [form]]; simp
  rw [z] at h
  have k := sgn_sq x y
  calc sgn x (-y) = (sgn x y * sgn x y) * sgn x (-y) := by rw [k, one_mul]
    _ = sgn x y * (sgn x y * sgn x (-y)) := by ring
    _ = sgn x y := by rw [← h, mul_one]

/-- A root with itself has the sign `−1`. -/
theorem sgn_self {x : V8} (n : ip x x = 8) : sgn x x = -1 := by
  rw [sgn, form_self, n]; norm_num

theorem sgn_swap {x y : V8} (hx : Lat x) (hy : Lat y) : sgn x y * sgn y x = (-1) ^ (ip x y / 4) := by
  have a := form_div hx hy; have b := form_div hy hx; have c := form_symm x y
  rw [sgn, sgn, ← zpow_add₀ neg_one_ne]; congr 1; omega

/-- Two roots at `120°`: the sign changes when they are exchanged, `[e_x, e_y] = −[e_y, e_x]`. -/
theorem sgn_skew {x y : V8} (hx : Lat x) (hy : Lat y) (h : ip x y = -4) : sgn x y = -sgn y x := by
  have a := sgn_swap hx hy
  rw [h] at a; norm_num at a
  linear_combination sgn y x * a - sgn x y * sgn_sq y x

theorem sgn_even {x y : V8} (hx : Lat x) (hy : Lat y) (h : ip x y = 0) : sgn x y = sgn y x := by
  have a := sgn_swap hx hy
  rw [h] at a; norm_num at a
  linear_combination sgn y x * a - sgn x y * sgn_sq y x

end RH.FamilyCoupling
