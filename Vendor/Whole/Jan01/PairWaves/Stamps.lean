import Vendor.Whole.Jan01.PairWaves.SolveTable
import Vendor.Whole.Dec30.WaysJoins.SpinGrow

/-!
# Two whole-number loads with the work of a quadrupole

For `Alone.lean`: what one pair puts on the lattice. A load is kept when `Σ v t(x, v) = 0` over the 24 links of every site, and that is all the lattice asks of a source.

* `cellStar`: on the eight sites round a hole, 1 on the ways of the cross `tx | yz` and `−1` on those of `ty | xz`. **`cell_stamp`**: the same from both ends and kept.
* `siteStar`: on a site with its 24 neighbours, from the areas of the triangles at the site. **`site_stamp`**: the same.
* `work`: the work of a load on a smooth free wave at the lowest order that is not 0, and `tide`, what the wave does to a body of finite size at rest.
* **`work_cell`**, **`work_site`**: on every free wave, in every direction and for every polarisation, the cell does `16/3` of `tide xx − tide yy` and the site `128` of `tide xy`.

**Triviality check.** The moments are two finite tables (`cell_moment`, `site_moment`); the cell's has parts with a trace besides, and they are 0 only because the wave is null, across and without trace.

**What it is not.** The work at the next orders, where the lattice and smooth space differ.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open RH.ThesisDirac RH.WaysJoins RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The two loads -/

theorem gram_minus (v : V4) : gramL (-v) (-v) = gramL v v := by simp only [gramL, Pi.neg_apply]; ring

/-- **On the eight sites round a hole**: 1 on the ways of the cross `tx | yz`, `−1` on those of `ty | xz`. -/
def cellStar (x v : V4) : ℤ := if gramL v v = 2 ∧ gramL x x = 1 ∧ gramL (x + v) (x + v) = 1 then (if cross v = 0 then 1 else if cross v = 1 then -1 else 0) else 0

/-- Twice the product of the two slanted areas of a triangle at the origin, `t x` and `t y`. -/
def area2 (a b : V4) : ℤ := 2 * ((a 0 * b 1 - a 1 * b 0) * (a 0 * b 2 - a 2 * b 0))

/-- **On a site and its 24 neighbours**: twice `area2` on a link between two neighbours, and `−8 v_x v_y` on the link to the neighbour `v`, which is less the sum of `area2` over its eight triangles (`spoke_sum`). -/
def siteStar (x v : V4) : ℤ :=
  if gramL v v = 2 then (if x = 0 then -8 * (v 1 * v 2) else if x + v = 0 then -8 * (x 1 * x 2) else if gramL x x = 2 ∧ gramL (x + v) (x + v) = 2 then 2 * area2 x (x + v) else 0) else 0

/-- The eight triangles on the link to a neighbour. -/
theorem spoke_sum : ∀ v ∈ ways, ∑ b ∈ ways, (if gramL v b = 1 then area2 v b else 0) = 8 * (v 1 * v 2) := by decide +kernel

/-- The places within one step. -/
def box3 : Finset V4 := (Finset.univ : Finset (Fin 4 → Fin 3)).image fun f i => ((f i : ℕ) : ℤ) - 1

theorem mem_box3 (x : V4) : x ∈ box3 ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := by
  rw [box3, Finset.mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩ i; have := (f i).2
    show -1 ≤ ((f i : ℕ) : ℤ) - 1 ∧ ((f i : ℕ) : ℤ) - 1 ≤ 1
    constructor <;> omega
  · intro h
    refine ⟨fun i => ⟨(x i + 1).toNat, by have := h i; omega⟩, Finset.mem_univ _, funext fun i => ?_⟩
    have := h i; show ((x i + 1).toNat : ℤ) - 1 = x i; omega

theorem small_box {x : V4} (h : gramL x x ≤ 2) : x ∈ box3 := (mem_box3 x).2 fun i => by
  have e := entry_le h i
  constructor <;> nlinarith

/-- What makes a stamp: whole numbers on the links near the origin, the same from both ends, and balanced at every site. -/
structure Stamp (S : V4 → V4 → ℤ) : Prop where
  supp : ∀ x v, S x v ≠ 0 → x ∈ box3
  back : ∀ x, ∀ v ∈ ways, S (x + v) (-v) = S x v
  kept : ∀ x μ, ∑ v ∈ ways, v μ * S x v = 0

theorem kept_of_box {S : V4 → V4 → ℤ} (h : ∀ x v, S x v ≠ 0 → x ∈ box3) (k : ∀ x ∈ box3, ∀ μ, ∑ v ∈ ways, v μ * S x v = 0) (x : V4) (μ : Fin 4) : ∑ v ∈ ways, v μ * S x v = 0 := by
  by_cases hx : x ∈ box3
  · exact k x hx μ
  · refine Finset.sum_eq_zero fun v _ => ?_
    have : S x v = 0 := by by_contra hn; exact hx (h x v hn)
    rw [this, mul_zero]

theorem cell_kept : ∀ x ∈ box3, ∀ μ, ∑ v ∈ ways, v μ * cellStar x v = 0 := by decide +kernel
theorem site_kept : ∀ x ∈ box3, ∀ μ, ∑ v ∈ ways, v μ * siteStar x v = 0 := by decide +kernel
theorem cross_back : ∀ v ∈ ways, cross (-v) = cross v := by decide +kernel

theorem cell_stamp : Stamp cellStar := by
  have s : ∀ x v, cellStar x v ≠ 0 → x ∈ box3 := fun x v h => by
    rw [cellStar] at h
    by_cases c : gramL v v = 2 ∧ gramL x x = 1 ∧ gramL (x + v) (x + v) = 1
    · exact small_box (by rw [c.2.1]; norm_num)
    · rw [if_neg c] at h; exact absurd rfl h
  refine ⟨s, fun x v hv => ?_, kept_of_box s cell_kept⟩
  rw [cellStar, cellStar, cross_back v hv, add_neg_cancel_right, gram_minus]
  have : (gramL v v = 2 ∧ gramL (x + v) (x + v) = 1 ∧ gramL x x = 1) ↔ (gramL v v = 2 ∧ gramL x x = 1 ∧ gramL (x + v) (x + v) = 1) := by tauto
  simp only [this]

theorem area_symm (a b : V4) : area2 a b = area2 b a := by rw [area2, area2]; ring

theorem site_stamp : Stamp siteStar := by
  have s : ∀ x v, siteStar x v ≠ 0 → x ∈ box3 := fun x v h => by
    rw [siteStar] at h
    split_ifs at h with h1 h2 h3 h4
    · subst h2; exact small_box (by simp [gramL])
    · have e : x = -v := eq_neg_of_add_eq_zero_left h3
      exact small_box (by rw [e, gram_minus, h1])
    · exact small_box h4.1.le
    · exact absurd rfl h
    · exact absurd rfl h
  refine ⟨s, fun x v hv => ?_, kept_of_box s site_kept⟩
  have v0 : v ≠ 0 := fun h => by rw [h, mem_ways_iff] at hv; simp [gramL] at hv
  have g2 := (mem_ways_iff v).1 hv
  rw [siteStar, siteStar, gram_minus, if_pos g2, if_pos g2, add_neg_cancel_right]
  by_cases h1 : x + v = 0
  · have e : x = -v := eq_neg_of_add_eq_zero_left h1
    have hx : x ≠ 0 := fun h => v0 (by rw [h, zero_add] at h1; exact h1)
    rw [if_pos h1, if_neg hx, if_pos h1, e]
  · by_cases h2 : x = 0
    · rw [if_neg h1, if_pos h2, if_pos h2, h2, zero_add]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, area_symm]
      have : (gramL (x + v) (x + v) = 2 ∧ gramL x x = 2) ↔ (gramL x x = 2 ∧ gramL (x + v) (x + v) = 2) := and_comm
      simp only [this]

/-! ## 2. The work on a free wave -/

/-- Three times twice the second moment of a link `v` from `x`: `6 ∫₀¹ (x + s v)_c (x + s v)_d ds`. -/
def six2 (x v : V4) (c d : Fin 4) : ℤ := 6 * (x c * x d) + 3 * (x c * v d + x d * v c) + 2 * (v c * v d)

/-- The second moments of a stamp. -/
def momentOf (S : V4 → V4 → ℤ) (a b c d : Fin 4) : ℤ := ∑ x ∈ box3, ∑ v ∈ ways, S x v * (v a * v b) * six2 x v c d

/-- One where the two are the same. -/
def dd (a b : Fin 4) : ℤ := if a = b then 1 else 0

/-- The second moments of a mass quadrupole `Q` in space: `T_00` has `2 Q_ij`, `T_0i` has `−Q_ij` with one time, `T_ij` has `2 Q_ij` with two times. -/
def quadOf (Q : Fin 4 → Fin 4 → ℤ) (a b c d : Fin 4) : ℤ :=
  2 * (dd a 0 * dd b 0 * Q c d + Q a b * (dd c 0 * dd d 0)) - (dd a 0 * dd c 0 * Q b d + dd a 0 * dd d 0 * Q b c + dd b 0 * dd c 0 * Q a d + dd b 0 * dd d 0 * Q a c)

/-- `xx − yy`. -/
def qP (a b : Fin 4) : ℤ := if a = 1 ∧ b = 1 then 1 else if a = 2 ∧ b = 2 then -1 else 0
/-- `xy + yx`. -/
def qX (a b : Fin 4) : ℤ := if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0

/-- The ways, one by one. -/
def wayL : List V4 := [![-1, -1, 0, 0], ![-1, 0, -1, 0], ![-1, 0, 0, -1], ![-1, 0, 0, 1], ![-1, 0, 1, 0], ![-1, 1, 0, 0], ![0, -1, -1, 0], ![0, -1, 0, -1], ![0, -1, 0, 1], ![0, -1, 1, 0], ![0, 0, -1, -1], ![0, 0, -1, 1], ![0, 0, 1, -1], ![0, 0, 1, 1], ![0, 1, -1, 0], ![0, 1, 0, -1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, -1, 0, 0], ![1, 0, -1, 0], ![1, 0, 0, -1], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]]
theorem wayL_ways : ways = wayL.toFinset := by decide +kernel
theorem wayL_once : wayL.Nodup := by decide +kernel
/-- The eight sites round a hole. -/
def unitL : List V4 := [![1, 0, 0, 0], ![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1], ![0, 0, 0, -1]]

/-- The moments over the sites that are not empty. -/
def momentL (L : List V4) (S : V4 → V4 → ℤ) (a b c d : Fin 4) : ℤ := (L.map fun x => (wayL.map fun v => S x v * (v a * v b) * six2 x v c d).sum).sum

theorem moment_list {L : List V4} (nd : L.Nodup) {S : V4 → V4 → ℤ} (hL : ∀ x ∈ L, x ∈ box3) (h : ∀ x ∈ box3, x ∉ L → ∀ v, S x v = 0) (a b c d : Fin 4) : momentOf S a b c d = momentL L S a b c d := by
  rw [momentOf, momentL, ← Finset.sum_subset (s₁ := L.toFinset) (fun x hx => hL x (List.mem_toFinset.1 hx)) (fun x hx hn => Finset.sum_eq_zero fun v _ => by rw [h x hx (fun c => hn (List.mem_toFinset.2 c)) v]; ring), List.sum_toFinset _ nd, wayL_ways]
  simp only [List.sum_toFinset _ wayL_once]

theorem moment_swap (S : V4 → V4 → ℤ) (a b c d : Fin 4) : momentOf S a b c d = momentOf S b a c d ∧ momentOf S a b c d = momentOf S a b d c := by
  constructor <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
  · ring
  · rw [six2, six2]; ring

/-- A table with both symmetries holds everywhere when it holds for `a ≤ b` and `c ≤ d`. -/
theorem by_order {f g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ} (hf : ∀ a b c d, f a b c d = f b a c d ∧ f a b c d = f a b d c) (hg : ∀ a b c d, g a b c d = g b a c d ∧ g a b c d = g a b d c)
    (h : ∀ a b c d, a ≤ b → c ≤ d → f a b c d = g a b c d) (a b c d : Fin 4) : f a b c d = g a b c d := by
  rcases le_total a b with p | p <;> rcases le_total c d with q | q
  · exact h _ _ _ _ p q
  · rw [(hf a b c d).2, (hg a b c d).2]; exact h _ _ _ _ p q
  · rw [(hf a b c d).1, (hg a b c d).1]; exact h _ _ _ _ p q
  · rw [(hf a b c d).1, (hg a b c d).1, (hf b a c d).2, (hg b a c d).2]; exact h _ _ _ _ p q

theorem quad_swap (Q : Fin 4 → Fin 4 → ℤ) (hQ : ∀ a b, Q a b = Q b a) (a b c d : Fin 4) : quadOf Q a b c d = quadOf Q b a c d ∧ quadOf Q a b c d = quadOf Q a b d c := by
  constructor
  · rw [quadOf, quadOf, hQ b a]; ring
  · rw [quadOf, quadOf, hQ d c]; ring

theorem site_list : ∀ a b c d : Fin 4, a ≤ b → c ≤ d → momentL (0 :: wayL) siteStar a b c d = 6 * 32 * quadOf qX a b c d := by decide +kernel

theorem site_moment (a b c d : Fin 4) : momentOf siteStar a b c d = 6 * 32 * quadOf qX a b c d := by
  have q := quad_swap qX (by decide)
  refine by_order (f := momentOf siteStar) (g := fun a b c d => 6 * 32 * quadOf qX a b c d) (moment_swap _) (fun a b c d => ⟨congrArg (6 * 32 * ·) (q a b c d).1, congrArg (6 * 32 * ·) (q a b c d).2⟩) (fun a b c d p r => ?_) a b c d
  rw [moment_list (L := 0 :: wayL) (by decide +kernel) (by decide +kernel) (fun x _ hn v => ?_)]
  · exact site_list a b c d p r
  · have x0 : x ≠ 0 := fun h => hn (h ▸ List.mem_cons_self)
    have xw : gramL x x ≠ 2 := fun h => hn (List.mem_cons_of_mem _ (List.mem_toFinset.1 (wayL_ways ▸ (mem_ways_iff x).2 h)))
    rw [siteStar]
    split_ifs with h1 h2 h3
    · exact absurd (by rw [eq_neg_of_add_eq_zero_left h2, gram_minus, h1]) xw
    · exact absurd h3.1 xw
    · rfl
    · rfl

/-- The parts that hold a trace, a step along `K` or the square of `K`. -/
def idle (Q : Fin 4 → Fin 4 → ℤ) (a b c d : Fin 4) : ℤ := -16 * (dd a b * Q c d) - 16 * (dd c d * Q a b) + 8 * (dd a c * Q b d + dd b c * Q a d + dd a d * Q b c + dd b d * Q a c)

theorem cell_list : ∀ a b c d : Fin 4, a ≤ b → c ≤ d → momentL unitL cellStar a b c d = 16 * quadOf qP a b c d + idle qP a b c d := by decide +kernel

/-- The cell has the moments of the quadrupole and, besides, parts that do no work. -/
theorem cell_moment (a b c d : Fin 4) : momentOf cellStar a b c d = 16 * quadOf qP a b c d + idle qP a b c d := by
  have s : ∀ a b, qP a b = qP b a := by decide
  have q := quad_swap qP s
  have i : ∀ a b c d, idle qP a b c d = idle qP b a c d ∧ idle qP a b c d = idle qP a b d c := by decide +kernel
  refine by_order (f := momentOf cellStar) (g := fun a b c d => 16 * quadOf qP a b c d + idle qP a b c d) (moment_swap _) (fun a b c d => ⟨congrArg₂ (16 * · + ·) (q a b c d).1 (i a b c d).1, congrArg₂ (16 * · + ·) (q a b c d).2 (i a b c d).2⟩) (fun a b c d p r => ?_) a b c d
  rw [moment_list (L := unitL) (by decide +kernel) (by decide +kernel) (fun x hx hn v => ?_)]
  · exact cell_list a b c d p r
  · have u : ∀ x ∈ box3, gramL x x = 1 → x ∈ unitL := by decide +kernel
    rw [cellStar, if_neg fun c => hn (u x hx c.2.1)]

/-- A free wave of smooth space at the lowest order: `K` null, and `e` symmetric, across `K` and without trace. -/
structure FreeTT (K : Fin 4 → ℂ) (e : Fin 4 → Fin 4 → ℂ) : Prop where
  null : ∑ a, K a * K a = 0
  symm : ∀ a b, e a b = e b a
  across : ∀ a, ∑ b, e a b * K b = 0
  trace : ∑ a, e a a = 0

/-- The tide of the wave: what it does to a body of finite size at rest. -/
def tide (K : Fin 4 → ℂ) (e : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) : ℂ := e 0 0 * (K i * K j) + e i j * (K 0 * K 0) - e 0 i * (K 0 * K j) - e 0 j * (K 0 * K i)

/-- **The work of a stamp on a wave**, at the lowest order that is not 0: along each link `e(v, v)` times the mean of `(K·y)²`. -/
def work (S : V4 → V4 → ℂ) (K : Fin 4 → ℂ) (e : Fin 4 → Fin 4 → ℂ) : ℂ :=
  ∑ x ∈ box3, ∑ v ∈ ways, S x v * (∑ a, ∑ b, e a b * (v a * v b)) * (((∑ c, K c * x c) ^ 2 + (∑ c, K c * x c) * (∑ c, K c * v c)) + (∑ c, K c * v c) ^ 2 / 3)

theorem four (s : ℂ) (A B : Fin 4 → Fin 4 → ℂ) : s * (∑ a, ∑ b, A a b) * (∑ c, ∑ d, B c d) = ∑ a, ∑ b, ∑ c, ∑ d, s * A a b * B c d := by
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem work_moment (S : V4 → V4 → ℤ) (K : Fin 4 → ℂ) (e : Fin 4 → Fin 4 → ℂ) : 6 * work (fun x v => (S x v : ℂ)) K e = ∑ a, ∑ b, ∑ c, ∑ d, (momentOf S a b c d : ℂ) * (e a b * (K c * K d)) := by
  have six : ∀ x v : V4, 6 * (((∑ c, K c * x c) ^ 2 + (∑ c, K c * x c) * (∑ c, K c * v c)) + (∑ c, K c * v c) ^ 2 / 3) = ∑ c, ∑ d, (six2 x v c d : ℂ) * (K c * K d) := fun x v => by
    simp only [six2, Fin.sum_univ_four]; push_cast; ring
  have one : ∀ x v : V4, 6 * ((S x v : ℂ) * (∑ a, ∑ b, e a b * (v a * v b)) * (((∑ c, K c * x c) ^ 2 + (∑ c, K c * x c) * (∑ c, K c * v c)) + (∑ c, K c * v c) ^ 2 / 3)) = ∑ a, ∑ b, ∑ c, ∑ d, ((S x v * (v a * v b) * six2 x v c d : ℤ) : ℂ) * (e a b * (K c * K d)) := fun x v => by
    rw [show ∀ s A B : ℂ, 6 * (s * A * B) = s * A * (6 * B) from fun s A B => by ring, six, four]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by push_cast; ring
  rw [work, Finset.mul_sum]
  simp only [Finset.mul_sum (s := ways), one]
  simp only [momentOf, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]

section free
variable {K : Fin 4 → ℂ} {e : Fin 4 → Fin 4 → ℂ}

/-- **The site load does the work of the quadrupole `xy + yx`**, 32 times, on every wave. -/
theorem work_site (h : FreeTT K e) : work (fun x v => (siteStar x v : ℂ)) K e = 128 * tide K e 1 2 := by
  have w := work_moment siteStar K e
  simp only [site_moment] at w
  have s := h.symm
  have e10 := s 1 0; have e20 := s 2 0; have e21 := s 2 1
  simp [Fin.sum_univ_four, quadOf, qX, dd] at w
  rw [tide]
  linear_combination (1 / 6 : ℂ) * w - 64 * (K 0 * K 2) * e10 - 64 * (K 0 * K 1) * e20 + 64 * (K 0 * K 0) * e21

/-- **The cell load does the work of the quadrupole `xx − yy`**, `8/3` times, on every wave. -/
theorem work_cell (h : FreeTT K e) : work (fun x v => (cellStar x v : ℂ)) K e = 16 / 3 * (tide K e 1 1 - tide K e 2 2) := by
  have w := work_moment cellStar K e
  simp only [cell_moment] at w
  have s := h.symm
  have n := h.null; have tr := h.trace; have a1 := h.across 1; have a2 := h.across 2
  have e10 := s 1 0; have e20 := s 2 0; have e21 := s 2 1; have e31 := s 3 1; have e32 := s 3 2
  simp only [Fin.sum_univ_four] at n tr a1 a2
  simp [Fin.sum_univ_four, quadOf, idle, qP, dd] at w
  simp only [e10, e20, e21, e31, e32] at w a1 a2
  rw [tide, tide]
  linear_combination (1 / 6 : ℂ) * w - (8 / 3) * (K 1 * K 1 - K 2 * K 2) * tr - (8 / 3) * (e 1 1 - e 2 2) * n + (16 / 3) * K 1 * a1 - (16 / 3) * K 2 * a2

end free

end RH.PairWaves

end

#print axioms RH.PairWaves.cell_stamp
#print axioms RH.PairWaves.site_stamp
#print axioms RH.PairWaves.work_site
#print axioms RH.PairWaves.work_cell
