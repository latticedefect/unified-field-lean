import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic
import Definitions.Def_U64_Designs

/-!
# The roots of E₈ on the horizon of an extremal hole: five latitudes, and the speeds of the horizon there

Tom's §5.5.9, "The velocity spectrum — five crystallographic latitudes on the Kerr horizon": for each root take the angle `θ` between its part in space, its first three coordinates, and the axis `(1, 1, 1)`; the horizon of the extremal hole has there the speed `v(θ) = sin θ/√(1 + cos²θ)`.

**What the tree had**, used by name. The 240 roots (`RH.GluedGenus.e8RootsDbl`, doubled coordinates) and the Kerr metric with its entries (`RH.GravityLaw.Horizon.kerrBL`). The counts were in Tom's text from Sage; `RH.ThesisCh8` names the sectors and gives counts from Python.

* **`horizon_speed`**: on a horizon of any Kerr hole, a root `r > 0` of `r² − 2Mr + a²`, the turning read off the metric is `Ω = −g_tφ/g_φφ = a/(r² + a²)`, and the speed of the horizon is `Ω √g_φφ = a sin θ/√(r² + a² cos²θ)`. **`extremal_speed`**: for `a = M` it is Tom's `sin θ/√(1 + cos²θ)`, and it is `1`, the speed of light, just on the equator (`equator`).
* **`root_sum`**: a sum over the roots of anything that depends on the part in space alone is a sum over the 35 parts: each even part of length² `0, 4, 8` belongs to `40, 10, 1` roots (length² `12` to none), each part `(±1, ±1, ±1)` to `16`.
* **`latitudes`**: so 40 roots have no part in space, and of the other 200 there are 32 with `v² = 0`, 6 with `1/5`, 60 with `1/2`, 96 with `4/5` and 6 with `1`. **`speed_sum`**: the sum of `v²` over the 200 is `114`. `speed_of_root`: this `v²` is the square of the horizon's speed at the root's angle.
* **`two_readings`**: two speeds belong to a latitude. Tom's `v = a sin θ/√Σ` is the speed of the horizon, `Ω √g_φφ`. It is also `sinh η`, with `η = arsinh (a sin θ/√Σ)` the rapidity the tree has for the hole's circle round the axis (`RH.ShannonGravity.BoostedCircle.spinB`, written out here). The speed that belongs to `η` as a boost is `tanh η`, for the extremal hole `sin θ/√2`.

**What it teaches.** The five latitudes are the angles of the cube's own directions to its diagonal: the diagonal, the face diagonals, the edges, the other diagonals, and the face diagonals at right angles. E₈ adds only how many roots lie over each.

**Triviality check.** The counts are 35 terms of small numbers; each fibre is a count of five coordinates.

**What it is not.** That the roots live on a hole's horizon is Tom's picture and not a theorem here. The choice of the first three coordinates as space is his.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.HorizonLatitudes

open Finset RH.GluedGenus RH.GravityLaw.Horizon

/-! ## The horizon's speed -/

/-- The place at radius `r` and angle `θ`. -/
def at_ (r θ : ℝ) : RH.GravityLaw.Coord 4 := ![0, r, θ, 0]

/-- **The speed of a horizon from the metric's own entries.** -/
theorem horizon_speed {M a r θ : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hD : Del M a r = 0) (h0 : 0 < θ) (h1 : θ < Real.pi) :
    -kerrBL M a (at_ r θ) 0 3 / kerrBL M a (at_ r θ) 3 3 = a / (r ^ 2 + a ^ 2) ∧
      a / (r ^ 2 + a ^ 2) * √(kerrBL M a (at_ r θ) 3 3) = a * Real.sin θ / √(Sig a r θ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hS : 0 < Sig a r θ := Sig_pos hr a θ
  have hR : 0 < r ^ 2 + a ^ 2 := by positivity
  have hM : 2 * M * r = r ^ 2 + a ^ 2 := by unfold Del at hD; linarith
  have h2 : Sig a r θ = r ^ 2 + a ^ 2 - a ^ 2 * Real.sin θ ^ 2 := by unfold Sig; linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ
  have g33 : kerrBL M a (at_ r θ) 3 3 = Real.sin θ ^ 2 * (r ^ 2 + a ^ 2) ^ 2 / Sig a r θ := by
    have : kerrBL M a (at_ r θ) 3 3 = Real.sin θ ^ 2 * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * Real.sin θ ^ 2 / Sig a r θ) := rfl
    rw [this, hM, eq_div_iff hS.ne', mul_assoc, add_mul, div_mul_cancel₀ _ hS.ne', h2]; ring
  have g03 : kerrBL M a (at_ r θ) 0 3 = -((r ^ 2 + a ^ 2) * a * Real.sin θ ^ 2 / Sig a r θ) := by
    have : kerrBL M a (at_ r θ) 0 3 = -(2 * M * r * a * Real.sin θ ^ 2 / Sig a r θ) := rfl
    rw [this, hM]
  constructor
  · rw [g33, g03]; field_simp
  · rw [g33, Real.sqrt_div (by positivity), ← mul_pow, Real.sqrt_sq (by positivity)]
    field_simp

/-- Tom's speed of the extremal horizon at the angle `θ`. -/
def speed (θ : ℝ) : ℝ := Real.sin θ / √(1 + Real.cos θ ^ 2)

/-- **The extremal hole**, `a = M`, with its horizon at `r = M`. -/
theorem extremal_speed {M θ : ℝ} (hM : 0 < M) (h0 : 0 < θ) (h1 : θ < Real.pi) :
    Del M M M = 0 ∧ M / (M ^ 2 + M ^ 2) * √(kerrBL M M (at_ M θ) 3 3) = speed θ := by
  have hD : Del M M M = 0 := by unfold Del; ring
  refine ⟨hD, ?_⟩
  rw [(horizon_speed hM.le hM hD h0 h1).2, speed, show Sig M M θ = M ^ 2 * (1 + Real.cos θ ^ 2) by unfold Sig; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hM.le, mul_div_mul_left _ _ hM.ne']

theorem speed_sq (θ : ℝ) : speed θ ^ 2 = (1 - Real.cos θ ^ 2) / (1 + Real.cos θ ^ 2) := by
  rw [speed, div_pow, Real.sq_sqrt (by positivity), Real.sin_sq]

/-- **The horizon moves at the speed of light just on the equator.** -/
theorem equator (θ : ℝ) : speed θ ^ 2 ≤ 1 ∧ (speed θ ^ 2 = 1 ↔ Real.cos θ = 0) := by
  have h : (0 : ℝ) < 1 + Real.cos θ ^ 2 := by positivity
  rw [speed_sq]
  refine ⟨by rw [div_le_one h]; nlinarith [sq_nonneg (Real.cos θ)], ?_⟩
  rw [div_eq_one_iff_eq h.ne']
  constructor
  · intro h1; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · intro h1; rw [h1]; ring

/-- **The two readings**: Tom's number is the speed of the horizon and `sinh η`; the speed of the boost `η` is `tanh η`, for the extremal hole `sin θ/√2`. -/
theorem two_readings {M : ℝ} (hM : 0 < M) (θ : ℝ) :
    Real.sinh (Real.arsinh (M * Real.sin θ / √(Sig M M θ))) = speed θ ∧
      Real.tanh (Real.arsinh (M * Real.sin θ / √(Sig M M θ))) = Real.sin θ / √2 := by
  have e : M * Real.sin θ / √(Sig M M θ) = speed θ := by
    rw [speed, show Sig M M θ = M ^ 2 * (1 + Real.cos θ ^ 2) by unfold Sig; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hM.le, mul_div_mul_left _ _ hM.ne']
  have h : (0 : ℝ) < 1 + Real.cos θ ^ 2 := by positivity
  rw [e]
  refine ⟨Real.sinh_arsinh _, ?_⟩
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, Real.cosh_arsinh,
    show 1 + speed θ ^ 2 = 2 / (1 + Real.cos θ ^ 2) by rw [speed_sq]; field_simp; ring, Real.sqrt_div (by norm_num), speed]
  have := (Real.sqrt_pos.2 h).ne'
  field_simp

/-! ## The roots over each part in space -/

/-- The part of a root in space. -/
def space (x : Fin 8 → ℤ) : ℤ × ℤ × ℤ := (x 0, x 1, x 2)

/-- A root from its part in space and the other five coordinates. -/
def glue (t : ℤ × ℤ × ℤ) (y : Fin 5 → ℤ) : Fin 8 → ℤ := ![t.1, t.2.1, t.2.2, y 0, y 1, y 2, y 3, y 4]

/-- The other five coordinates. -/
def rest (x : Fin 8 → ℤ) : Fin 5 → ℤ := ![x 3, x 4, x 5, x 6, x 7]

theorem glue_rest {t : ℤ × ℤ × ℤ} {x : Fin 8 → ℤ} (h : space x = t) : glue t (rest x) = x := by
  subst h; funext i; fin_cases i <;> rfl

theorem rest_glue (t : ℤ × ℤ × ℤ) (y : Fin 5 → ℤ) : rest (glue t y) = y := by funext i; fin_cases i <;> rfl

theorem space_glue (t : ℤ × ℤ × ℤ) (y : Fin 5 → ℤ) : space (glue t y) = t := rfl

def five (S : Finset ℤ) : Finset (Fin 5 → ℤ) := Fintype.piFinset fun _ => S

def len (t : ℤ × ℤ × ℤ) : ℤ := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2
def along (t : ℤ × ℤ × ℤ) : ℤ := t.1 + t.2.1 + t.2.2

theorem even_mem {t : ℤ × ℤ × ℤ} (h1 : t.1 ∈ ({-2, 0, 2} : Finset ℤ)) (h2 : t.2.1 ∈ ({-2, 0, 2} : Finset ℤ)) (h3 : t.2.2 ∈ ({-2, 0, 2} : Finset ℤ))
    (y : Fin 5 → ℤ) : glue t y ∈ e8RootsDbl ↔ y ∈ (five {-2, 0, 2}).filter fun y => ∑ i, y i ^ 2 = 8 - len t := by
  obtain ⟨a, b, c⟩ := t
  have sq : ∀ u : ℤ, u = -2 ∨ u = 0 ∨ u = 2 → ∃ k, u ^ 2 = 2 * u + 8 * k ∧ u % 2 = 0 := by
    rintro u (rfl | rfl | rfl)
    exacts [⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩]
  simp only [mem_insert, mem_singleton] at h1 h2 h3
  simp only [e8RootsDbl, five, mem_union, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton, InE8Dbl, Fin.forall_fin_succ, Fin.sum_univ_succ, glue, len]
  simp
  constructor
  · rintro (h | h)
    · obtain ⟨⟨-, -, -, h⟩, -, hq⟩ := h
      exact ⟨h, by linarith⟩
    · obtain ⟨⟨u, -⟩, -⟩ := h
      clear h2 h3
      exfalso; omega
  · rintro ⟨⟨y0, y1, y2, y3, y4⟩, hq⟩
    obtain ⟨k0, e0, p0⟩ := sq _ h1
    obtain ⟨k1, e1, p1⟩ := sq _ h2
    obtain ⟨k2, e2, p2⟩ := sq _ h3
    obtain ⟨k3, e3, p3⟩ := sq _ y0
    obtain ⟨k4, e4, p4⟩ := sq _ y1
    obtain ⟨k5, e5, p5⟩ := sq _ y2
    obtain ⟨k6, e6, p6⟩ := sq _ y3
    obtain ⟨k7, e7, p7⟩ := sq _ y4
    left
    refine ⟨⟨h1, h2, h3, y0, y1, y2, y3, y4⟩, ⟨?_, ?_⟩, ?_⟩ <;> clear h1 h2 h3 y0 y1 y2 y3 y4 <;> omega

theorem odd_mem {t : ℤ × ℤ × ℤ} (h1 : t.1 ∈ ({-1, 1} : Finset ℤ)) (h2 : t.2.1 ∈ ({-1, 1} : Finset ℤ)) (h3 : t.2.2 ∈ ({-1, 1} : Finset ℤ))
    (y : Fin 5 → ℤ) : glue t y ∈ e8RootsDbl ↔ y ∈ (five {-1, 1}).filter fun y => (∑ i, y i) % 4 = (-along t) % 4 := by
  obtain ⟨a, b, c⟩ := t
  have sq : ∀ u : ℤ, u = -1 ∨ u = 1 → u ^ 2 = 1 ∧ u % 2 = 1 := by rintro u (rfl | rfl) <;> norm_num
  simp only [mem_insert, mem_singleton] at h1 h2 h3
  simp only [e8RootsDbl, five, mem_union, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton, InE8Dbl, Fin.forall_fin_succ, Fin.sum_univ_succ, glue, along]
  simp
  constructor
  · rintro (h | h)
    · obtain ⟨⟨u, -⟩, -⟩ := h
      clear h2 h3
      exfalso; omega
    · obtain ⟨⟨-, -, -, h⟩, ⟨-, hq⟩, -⟩ := h
      exact ⟨h, by clear h h1 h2 h3; omega⟩
  · rintro ⟨⟨y0, y1, y2, y3, y4⟩, hq⟩
    obtain ⟨e0, p0⟩ := sq _ h1
    obtain ⟨e1, p1⟩ := sq _ h2
    obtain ⟨e2, p2⟩ := sq _ h3
    obtain ⟨e3, p3⟩ := sq _ y0
    obtain ⟨e4, p4⟩ := sq _ y1
    obtain ⟨e5, p5⟩ := sq _ y2
    obtain ⟨e6, p6⟩ := sq _ y3
    obtain ⟨e7, p7⟩ := sq _ y4
    right
    refine ⟨⟨h1, h2, h3, y0, y1, y2, y3, y4⟩, ⟨?_, ?_⟩, ?_⟩ <;> clear h1 h2 h3 y0 y1 y2 y3 y4 <;> omega

/-- The parts in space: 27 even and 8 odd. -/
def evens : Finset (ℤ × ℤ × ℤ) := ({-2, 0, 2} : Finset ℤ) ×ˢ ({-2, 0, 2} : Finset ℤ) ×ˢ ({-2, 0, 2} : Finset ℤ)
def odds : Finset (ℤ × ℤ × ℤ) := ({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ) ×ˢ ({-1, 1} : Finset ℤ)

/-- How many roots lie over a part in space. -/
def lying (t : ℤ × ℤ × ℤ) : ℕ := if t ∈ odds then 16 else if len t = 0 then 40 else if len t = 4 then 10 else if len t = 8 then 1 else 0

theorem fibre_card {t : ℤ × ℤ × ℤ} {P : Finset (Fin 5 → ℤ)} (h : ∀ y, glue t y ∈ e8RootsDbl ↔ y ∈ P) : #{x ∈ e8RootsDbl | space x = t} = #P := by
  refine card_nbij' rest (glue t) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y _ => rest_glue t y)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact (h _).1 (by rwa [glue_rest h2])
  · exact mem_filter.2 ⟨(h y).2 hy, space_glue t y⟩
  · exact glue_rest (mem_filter.1 hx).2

theorem five_even : #((five {-2, 0, 2}).filter fun y => ∑ i, y i ^ 2 = 8) = 40 ∧ #((five {-2, 0, 2}).filter fun y => ∑ i, y i ^ 2 = 4) = 10 ∧
    #((five {-2, 0, 2}).filter fun y => ∑ i, y i ^ 2 = 0) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem five_odd : #((five {-1, 1}).filter fun y => (∑ i, y i) % 4 = 1) = 16 ∧ #((five {-1, 1}).filter fun y => (∑ i, y i) % 4 = 3) = 16 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem over_even {t : ℤ × ℤ × ℤ} (ht : t ∈ evens) : #{x ∈ e8RootsDbl | space x = t} = lying t := by
  have h := ht
  simp only [evens, mem_product] at h
  rw [fibre_card (even_mem h.1 h.2.1 h.2.2)]
  have hc : t ∉ odds ∧ (len t = 0 ∨ len t = 4 ∨ len t = 8 ∨ len t = 12) := by
    revert t; decide
  rw [lying, if_neg hc.1]
  rcases hc.2 with h | h | h | h <;> rw [h]
  · exact five_even.1
  · exact five_even.2.1
  · exact five_even.2.2
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), card_eq_zero, filter_eq_empty_iff]
    intro y _ hy
    have : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    omega

theorem over_odd {t : ℤ × ℤ × ℤ} (ht : t ∈ odds) : #{x ∈ e8RootsDbl | space x = t} = lying t := by
  have h := ht
  simp only [odds, mem_product] at h
  rw [fibre_card (odd_mem h.1 h.2.1 h.2.2), lying, if_pos ht]
  have hc : (-along t) % 4 = 1 ∨ (-along t) % 4 = 3 := by revert t; decide
  rcases hc with h | h <;> rw [h]
  exacts [five_odd.1, five_odd.2]

theorem space_mem {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) : space x ∈ evens ∪ odds := by
  simp only [e8RootsDbl, mem_union, mem_filter, Fintype.mem_piFinset] at hx
  rcases hx with h | h
  · exact mem_union_left _ (mem_product.2 ⟨h.1 0, mem_product.2 ⟨h.1 1, h.1 2⟩⟩)
  · exact mem_union_right _ (mem_product.2 ⟨h.1 0, mem_product.2 ⟨h.1 1, h.1 2⟩⟩)

/-- **A sum over the roots of what depends on the part in space alone.** -/
theorem root_sum {A : Type*} [AddCommMonoid A] (F : ℤ × ℤ × ℤ → A) :
    ∑ x ∈ e8RootsDbl, F (space x) = ∑ t ∈ evens ∪ odds, lying t • F t := by
  rw [← sum_fiberwise_of_maps_to (fun _ h => space_mem h)]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2] : ∀ x ∈ {x ∈ e8RootsDbl | space x = t}, F (space x) = F t), sum_const,
    (mem_union.1 ht).elim over_even over_odd]

/-- The square of the horizon's speed at the angle of a part in space, in whole numbers: `cos²θ = (x + y + z)²/(3(x² + y² + z²))`. -/
def speed2 (t : ℤ × ℤ × ℤ) : ℚ := (3 * len t - along t ^ 2 : ℤ) / (3 * len t + along t ^ 2 : ℤ)

/-- **It is the square of the horizon's speed at the root's angle.** -/
theorem speed_of_root {t : ℤ × ℤ × ℤ} (ht : 0 < len t) {θ : ℝ} (hθ : Real.cos θ = along t / (√3 * √(len t))) : speed θ ^ 2 = (speed2 t : ℝ) := by
  have h : (0 : ℝ) < len t := by exact_mod_cast ht
  have h2 : (0 : ℝ) < 3 * len t + (along t : ℝ) ^ 2 := by positivity
  rw [speed_sq, hθ, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h.le, speed2]
  push_cast
  field_simp

/-- How many roots have a part in space with a property. -/
theorem root_count (P : ℤ × ℤ × ℤ → Prop) [DecidablePred P] : #{x ∈ e8RootsDbl | P (space x)} = ∑ t ∈ evens ∪ odds, lying t * if P t then 1 else 0 := by
  rw [card_filter, root_sum (fun t => if P t then 1 else 0)]; rfl

/-- **The five latitudes.** -/
theorem latitudes : #{x ∈ e8RootsDbl | len (space x) = 0} = 40 ∧
    #{x ∈ e8RootsDbl | len (space x) ≠ 0 ∧ speed2 (space x) = 0} = 32 ∧
    #{x ∈ e8RootsDbl | len (space x) ≠ 0 ∧ speed2 (space x) = 1 / 5} = 6 ∧
    #{x ∈ e8RootsDbl | len (space x) ≠ 0 ∧ speed2 (space x) = 1 / 2} = 60 ∧
    #{x ∈ e8RootsDbl | len (space x) ≠ 0 ∧ speed2 (space x) = 4 / 5} = 96 ∧
    #{x ∈ e8RootsDbl | len (space x) ≠ 0 ∧ speed2 (space x) = 1} = 6 := by
  refine ⟨(root_count fun t => len t = 0).trans ?_, (root_count fun t => len t ≠ 0 ∧ speed2 t = 0).trans ?_, (root_count fun t => len t ≠ 0 ∧ speed2 t = 1 / 5).trans ?_,
    (root_count fun t => len t ≠ 0 ∧ speed2 t = 1 / 2).trans ?_, (root_count fun t => len t ≠ 0 ∧ speed2 t = 4 / 5).trans ?_, (root_count fun t => len t ≠ 0 ∧ speed2 t = 1).trans ?_⟩ <;>
    decide +kernel

/-- **The sum of the squares of the speeds** over the roots with a part in space. -/
theorem speed_sum : ∑ x ∈ e8RootsDbl with len (space x) ≠ 0, speed2 (space x) = 114 := by
  rw [sum_filter, root_sum (fun t => if len t ≠ 0 then speed2 t else 0)]
  decide +kernel

end RH.NightLight.HorizonLatitudes

#print axioms RH.NightLight.HorizonLatitudes.horizon_speed
#print axioms RH.NightLight.HorizonLatitudes.extremal_speed
#print axioms RH.NightLight.HorizonLatitudes.equator
#print axioms RH.NightLight.HorizonLatitudes.two_readings
#print axioms RH.NightLight.HorizonLatitudes.root_sum
#print axioms RH.NightLight.HorizonLatitudes.speed_of_root
#print axioms RH.NightLight.HorizonLatitudes.latitudes
#print axioms RH.NightLight.HorizonLatitudes.speed_sum
