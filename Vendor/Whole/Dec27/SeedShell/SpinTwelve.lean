import Vendor.Whole.Dec27.SeedShell.ShellFiftyFive
import Vendor.Whole.Dec26.LightCoupling.TwelveRound
import Vendor.Whole.Dec14.Jitterbug.Jitterbug
import Vendor.Whole.Dec23.CubeGlue.CubeFlux
import Vendor.Whole.Nov07.KerrComplexTime
import Definitions.Def_U64_MyersPerry

/-!
# Spin `11/2`: the twelve, the 144, the stop at eleven and the seven, along (111)

Tom, 2026-12-27: "if this is the central seed.. does it give 144 modes and 7 are blocked", "along the 111 path?", "Spin = N-1/2".

**What the tree had**, used by name: `RH.OneUnit.mult`, `seven_signed`, `RH.TwelveRound.symmetric_closed`, `ringing_seven` (the cube's five and seven),
the hole on every rung (`foldKerr_horizons`, `foldKerr_ratio`), Myers and Perry's planes (`rotationPlanes`), Clebsch and Gordan's rule (`chi_mul`), the
jitterbug `P(t)` (`P_is_screw`: each triangle turns about its own (111) axis and slides along it).

**The count.** `RH.OneUnit` had the stop at the eleventh harmonic put in by hand. Tom's rule gives it.
* **`pair_character`**: twelve states are a spin `11/2`, and pairs of them are the harmonics of degree `0, 1, …, 11` and no more: `χ² = χ₀ + χ₂ + … + χ₂₂`.
  `pairs_of_states`: `1 + 3 + … + 23 = 12²`. **`horizons_twelve`**: the rung `D = 12` is the hole with horizons `½` and `11/2`, their ratio 11.
* **`unsigned_are_planes`**: for `D = 4, 6, 8, 10, 12` the modes below degree `D` that no move of the cube changes are as many as the planes a hole of dimension `D`
  turns in, `spinAxis D − ½`. `planes_stop`: at 14 it fails, 7 against 6. **`seven_from_spin`**: at twelve states there are twelve one-fold modes, five are the
  planes, and the seven left carry a sign.

**The path.** The jitterbug is one motion from the icosahedron to the cuboctahedron, and the tetrahedron's moves keep every stage (`stretch_move`).
* **`seed_unsigned`**, **`seed_no_sign`**: at the icosahedron four patterns on the `12 × 12` pairs carry no sign and none carries one: the icosahedron's turns allow no
  sign at all, every one being a product of two squares. `144 − 0`.
* `between`: at a general stage eight and four, `144 − 4 = 140`. At the cuboctahedron five and seven, `137` (`RH.TwelveRound.ringing_137`).
* **`golden_neighbours`**: the icosahedron's five neighbours are the cuboctahedron's four at `60°` and one across a square, and which one is a sign, `tw`, opposite at `φ` and
  `1/φ`. **`tw_signed`**: that sign is one of the seven, of the kind that flips in the mirrors `x ↔ y`. The seed carries it; the other six it does not.
* **`open_along_111`**, `closed_along_111`: the blocked modes are zero towards the neighbours, along `(1, 1, 0)` (`RH.OneUnit.signed_zero_at_contact`). Along `(1, 1, 1)`
  the three that flip in `x ↔ y` stay zero, and the four at degrees 3, 7, 9 and 11 do not: they are given here, harmonic, with their signs and their values.

**What is not here.** Why a mode that carries a sign holds no share of the coupling: that is still put in. A map from the planes of the hole to the modes:
`unsigned_are_planes` is an equality of two counts over one round, and it stops. That a pattern count is the dimension of a space of patterns is the character
formula, as in `RH.TwelveRound`.

**Triviality check.** `pairs_of_states` is the sum of odd numbers; the content is `pair_character` with `D = 12`. `seven_from_spin` is `12 − 5`, once the 12 and the 5 are had.
`seed_no_sign` is that the binary icosahedral group is perfect.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SeedShell

open Finset RH.OneUnit RH.TwelveRound RH.FoldOrbits RH.KerrComplexTime RH.GluedGenus
open scoped goldenRatio

/-! ### Twelve states -/

/-- `N` states, `N²` pairs, the harmonics of degree below `N`. -/
theorem pairs_of_states (N : ℕ) : ∑ l ∈ range N, (2 * l + 1) = N ^ 2 := by
  induction N with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- The last degree is twice the spin: `2 · spinAxis N = N − 1`. -/
theorem last_degree (N : ℝ) : 2 * spinAxis N = N - 1 := by unfold spinAxis; ring

open StatementsV3 YMCentre.Toy2D in
/-- **Pairs of twelve states are the harmonics up to the eleventh.** The character of spin `11/2` squared is the sum of the characters of degree `0, …, 11`. -/
theorem pair_character (U : SUN 2) : chiK 11 U * chiK 11 U = ∑ l ∈ range 12, chiK (2 * l) U := by
  simpa using RH.CubeGlue.chi_mul 11 11 le_rfl U

/-- **The rung of twelve**: horizons at `½` and `11/2`, ratio 11. -/
theorem horizons_twelve : rm (12 / 4) (Real.sqrt (12 - 1) / 2) = 1 / 2 ∧ rp (12 / 4) (Real.sqrt (12 - 1) / 2) = 11 / 2 ∧
    km (12 / 4) (Real.sqrt (12 - 1) / 2) / kp (12 / 4) (Real.sqrt (12 - 1) / 2) = 11 := by
  have h := foldKerr_horizons (D := 12) (by norm_num)
  refine ⟨h.2, h.1.trans (by unfold spinAxis; norm_num), (foldKerr_ratio (D := 12) (by norm_num)).trans (by norm_num)⟩

/-- **Modes without a sign are the planes a hole turns in**, in every even dimension from 4 to 12. -/
theorem unsigned_are_planes : ∀ D ∈ [4, 6, 8, 10, 12], ∑ l ∈ range D, mult 1 1 l = rotationPlanes D := by
  intro D hD
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl <;> simp only [symmetric_closed] <;> decide

/-- It stops after the first round: 7 against 6 at dimension 14. -/
theorem planes_stop : ∑ l ∈ range 14, mult 1 1 l = 7 ∧ rotationPlanes 14 = 6 := by
  constructor
  · simp only [symmetric_closed]; decide
  · decide

/-- **The seven, from the spin**: at twelve states there are twelve one-fold modes; `spinAxis 12 − ½ = 5` of them carry no sign; the seven left do. -/
theorem seven_from_spin :
    spinAxis 12 - 1 / 2 = 5 ∧ ∑ l ∈ range 12, mult 1 1 l = 5 ∧ ∑ l ∈ range 12, (mult 1 1 l + mult 1 (-1) l + mult (-1) 1 l + mult (-1) (-1) l) = 12 ∧
      ∑ l ∈ range 12, (mult 1 (-1) l + mult (-1) 1 l + mult (-1) (-1) l) = 12 - 5 := by
  obtain ⟨-, -, -, h7, h5⟩ := seven_signed
  refine ⟨by unfold spinAxis; norm_num, h5, ?_, by rw [h7]; norm_num⟩
  have : ∀ l ∈ range 12, mult 1 1 l + mult 1 (-1) l + mult (-1) 1 l + mult (-1) (-1) l = mult 1 1 l + (mult 1 (-1) l + mult (-1) 1 l + mult (-1) (-1) l) :=
    fun l _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, h5, h7]; norm_num

/-! ### The seed -/

/-- Twice the imaginary part of a fifth-turn: its axis. -/
def axisOf (z : GoldenIcosian.Q8) : Jitterbug.V3 := ![gold z.x1, gold z.x2, gold z.x3]

/-- **The axes of the twelve fifth-turns are the jitterbug's golden stage** `P(φ)`, the icosahedron. -/
theorem axes_golden (v : Jitterbug.V3) : (∃ z ∈ fifths, axisOf z = v) ↔ v ∈ Jitterbug.P φ := by
  have h : (fifths.map fun z => (z.x1, z.x2, z.x3)).Perm
      [((0, 0), (1, 0), (0, 1)), ((0, 0), (1, 0), (0, -1)), ((0, 0), (-1, 0), (0, 1)), ((0, 0), (-1, 0), (0, -1)), ((0, 1), (0, 0), (1, 0)), ((0, -1), (0, 0), (1, 0)),
        ((0, 1), (0, 0), (-1, 0)), ((0, -1), (0, 0), (-1, 0)), ((1, 0), (0, 1), (0, 0)), ((1, 0), (0, -1), (0, 0)), ((-1, 0), (0, 1), (0, 0)),
        ((-1, 0), (0, -1), (0, 0))] := by decide +kernel
  have e : (∃ z ∈ fifths, axisOf z = v) ↔ ∃ t ∈ fifths.map fun z => (z.x1, z.x2, z.x3), (![gold t.1, gold t.2.1, gold t.2.2] : Jitterbug.V3) = v := by
    simp [axisOf]
  rw [e, Jitterbug.mem_P]
  simp only [h.mem_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, gold]
  simp [eq_comm]

/-- **Four patterns without a sign**: by the character formula over the 120 units, which turn the twelve axes among themselves. -/
theorem seed_unsigned : (GoldenIcosian.units.map fun u => (fifths.filter fun z => u.mulRaw z = z.mulRaw u).length ^ 2).sum = 120 * 4 := by decide +kernel

/-- The four are the four angles: 12 pairs at `0°`, 60 at the neighbours, 60 at their opposites, 12 at `180°`. -/
theorem seed_angles : (fifths.flatMap fun z => fifths.map fun w => GoldenIcosian.cm z.x1 w.x1 + GoldenIcosian.cm z.x2 w.x2 + GoldenIcosian.cm z.x3 w.x3).Perm
    (List.replicate 12 (2, 1) ++ List.replicate 60 (0, 1) ++ List.replicate 60 (0, -1) ++ List.replicate 12 (-2, -1)) := by decide +kernel

theorem units_squares : (∀ a ∈ GoldenIcosian.units, (a.mulRaw a).half ∈ GoldenIcosian.units) ∧
    ∀ u ∈ GoldenIcosian.units, ∃ a ∈ GoldenIcosian.units, ∃ b ∈ GoldenIcosian.units, ((a.mulRaw a).half.mulRaw (b.mulRaw b).half).half = u := by
  constructor <;> decide +kernel

/-- **No sign on the seed**: a sign for each unit icosian that respects their product is always plus. -/
theorem seed_no_sign (χ : GoldenIcosian.Q8 → ℤˣ) (h : ∀ u ∈ GoldenIcosian.units, ∀ v ∈ GoldenIcosian.units, χ (u.mulRaw v).half = χ u * χ v) :
    ∀ u ∈ GoldenIcosian.units, χ u = 1 := by
  intro u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := units_squares.2 u hu
  rw [h _ (units_squares.1 a ha) _ (units_squares.1 b hb), h a ha a ha, h b hb b hb, Int.units_mul_self, Int.units_mul_self, one_mul]

/-! ### Between the seed and the cube -/

/-- The point of the stage `t` that a contact of the close packing comes from. -/
def stretch (t : ℝ) (c : Fin 3 → ℤ) : Jitterbug.V3 := fun i => if c (i + 2) = 0 then (c i : ℝ) else c i * t

/-- A move on real points. -/
def moveR (g : Move) (v : Jitterbug.V3) : Jitterbug.V3 := fun i => ((g.2 i : ℤ) : ℝ) * v (g.1 i)

theorem even_cyclic : ∀ s : Equiv.Perm (Fin 3), Equiv.Perm.sign s = 1 → ∀ i, s (i + 2) = s i + 2 := by decide

/-- **The tetrahedron's moves keep every stage**: signs and cyclic shifts carry the stage `t` to itself, for every `t`. -/
theorem stretch_move (t : ℝ) (g : Move) (hg : Equiv.Perm.sign g.1 = 1) (c : Fin 3 → ℤ) : stretch t (move g c) = moveR g (stretch t c) := by
  funext i
  have hz : move g c (i + 2) = 0 ↔ c (g.1 i + 2) = 0 := by
    simp only [move, even_cyclic g.1 hg i, mul_eq_zero, Units.ne_zero, false_or]
  simp only [stretch, moveR, hz]
  split_ifs <;> simp only [move] <;> push_cast <;> ring

theorem contacts_list : contacts 2 = {![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1], ![1, 0, 1], ![-1, 0, 1], ![1, 0, -1], ![-1, 0, -1], ![1, 1, 0], ![1, -1, 0],
    ![-1, 1, 0], ![-1, -1, 0]} := by decide +kernel

/-- The stage `t` of the jitterbug is the twelve contacts, stretched. -/
theorem stretch_stage (t : ℝ) (v : Jitterbug.V3) : v ∈ Jitterbug.P t ↔ ∃ c ∈ contacts 2, stretch t c = v := by
  have e : ∀ a b c : ℤ, stretch t ![a, b, c] = ![if c = 0 then (a : ℝ) else a * t, if a = 0 then (b : ℝ) else b * t, if b = 0 then (c : ℝ) else c * t] := fun a b c => by
    funext i; fin_cases i <;> rfl
  rw [Jitterbug.mem_P, contacts_list]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, e]
  simp [eq_comm]

/-- 24 times the number of patterns that the tetrahedron's moves, with the mirrors `z → −z`, change by the sign `a`. -/
def ringT (a : ℕ) : ℤ :=
  ∑ g : Move, if Equiv.Perm.sign g.1 = 1 then (∏ i, (g.2 i : ℤ)) ^ a * (((contacts 2).filter fun v => move g v = v).card : ℤ) ^ 2 else 0

/-- **At a general stage** eight patterns carry no sign and four do: `144 − 4 = 140`. -/
theorem between : ringT 0 = 24 * 8 ∧ ringT 1 = 24 * 4 ∧ ((contacts 2).card : ℤ) ^ 2 - ringT 1 / 24 = 140 := by
  have h1 : ringT 1 = 24 * 4 := by decide +kernel
  refine ⟨by decide +kernel, h1, ?_⟩
  rw [h1, ringing_seven.1]; norm_num

/-! ### The twist -/

/-- The inner product of two contacts. -/
def ip (u v : Fin 3 → ℤ) : ℤ := ∑ i, u i * v i

/-- The parts of the inner product at the stage `t` with `1`, `t` and `t²`. -/
def part (k : ℕ) (u v : Fin 3 → ℤ) : ℤ := ∑ i, if (if u (i + 2) = 0 then 0 else 1) + (if v (i + 2) = 0 then 0 else 1) = k then u i * v i else 0

theorem stage_ip (t : ℝ) (u v : Fin 3 → ℤ) : ∑ i, stretch t u i * stretch t v i = part 0 u v + part 1 u v * t + part 2 u v * t ^ 2 := by
  simp only [part, stretch, Int.cast_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u (i + 2) = 0 <;> by_cases h' : v (i + 2) = 0 <;> simp [h, h'] <;> ring

/-- **The twist**: which way across each square, `±1` on the pairs at `90°` and 0 on the others. -/
def tw (u v : Fin 3 → ℤ) : ℤ := if ip u v = 0 then part 2 u v else 0

theorem tw_values : ∀ u ∈ contacts 2, ∀ v ∈ contacts 2, (tw u v = 0 ↔ ip u v ≠ 0) ∧ (tw u v = 0 ∨ tw u v = 1 ∨ tw u v = -1) := by decide +kernel

/-- **The seed's five neighbours are the cube's four and one across a square**, chosen by the twist, and the two golden stages choose oppositely. -/
theorem golden_neighbours : ∀ u ∈ contacts 2, ∀ v ∈ contacts 2,
    (∑ i, stretch φ u i * stretch φ v i = φ ↔ ip u v = 1 ∨ tw u v = 1) ∧ (∑ i, stretch φ⁻¹ u i * stretch φ⁻¹ v i = φ⁻¹ ↔ ip u v = 1 ∨ tw u v = -1) := by
  have key : ∀ u ∈ contacts 2, ∀ v ∈ contacts 2, ((part 0 u v + part 2 u v, part 1 u v + part 2 u v) = ((0, 1) : ℤ × ℤ) ↔ ip u v = 1 ∨ tw u v = 1) ∧
      ((part 0 u v - part 1 u v + 2 * part 2 u v, part 1 u v - part 2 u v) = ((-1, 1) : ℤ × ℤ) ↔ ip u v = 1 ∨ tw u v = -1) := by decide +kernel
  intro u hu v hv
  have hs := Real.goldenRatio_sq
  have hi : φ⁻¹ = φ - 1 := RH.Connect.H4Fold.inv_gold_eq
  rw [← (key u hu v hv).1, ← (key u hu v hv).2, stage_ip, stage_ip]
  constructor
  · rw [← gold_injective.eq_iff]; simp only [gold]; push_cast
    constructor <;> intro h
    · linear_combination h - (part 2 u v : ℝ) * hs
    · linear_combination h + (part 2 u v : ℝ) * hs
  · rw [← gold_injective.eq_iff, hi]; simp only [gold]; push_cast
    constructor <;> intro h
    · linear_combination h - (part 2 u v : ℝ) * hs
    · linear_combination h + (part 2 u v : ℝ) * hs

/-- **The twist is one of the seven**: the cube's moves change it by the sign of the mirrors `x ↔ y`. -/
theorem tw_signed : ∀ g : Move, ∀ u ∈ contacts 2, ∀ v ∈ contacts 2, tw (move g u) (move g v) = sgn 0 1 g * tw u v := by decide +kernel

/-! ### Along (1, 1, 1) -/

/-- **A mode that flips in the mirrors `x ↔ y` is zero all along `(1, 1, 1)`**: the axis lies in the mirror. -/
theorem closed_along_111 (f : ℝ → ℝ → ℝ → ℝ) (hs : ∀ x y z, f y x z = -f x y z) (r : ℝ) : f r r r = 0 := by have := hs r r r; linarith

/-- Polynomials as lists of `c xᵃ yᵇ zᶜ`. -/
abbrev Pol := List (ℤ × ℕ × ℕ × ℕ)

/-- The value. -/
def ev (p : Pol) (x y z : ℝ) : ℝ := (p.map fun m => (m.1 : ℝ) * x ^ m.2.1 * y ^ m.2.2.1 * z ^ m.2.2.2).sum

/-- The three derivatives. -/
def dx (p : Pol) : Pol := p.map fun m => (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2)
/-- In `y`. -/
def dy (p : Pol) : Pol := p.map fun m => (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2)
/-- In `z`. -/
def dz (p : Pol) : Pol := p.map fun m => (m.1 * m.2.2.2, m.2.1, m.2.2.1, m.2.2.2 - 1)

theorem ev_cons (m : ℤ × ℕ × ℕ × ℕ) (p : Pol) (x y z : ℝ) : ev (m :: p) x y z = (m.1 : ℝ) * x ^ m.2.1 * y ^ m.2.2.1 * z ^ m.2.2.2 + ev p x y z := by simp [ev]

theorem hasDerivAt_x (p : Pol) (x y z : ℝ) : HasDerivAt (fun t => ev p t y z) (ev (dx p) x y z) x := by
  induction p with
  | nil => simpa [ev, dx] using hasDerivAt_const x (0 : ℝ)
  | cons m p ih =>
    have h := ((((hasDerivAt_pow m.2.1 x).const_mul (m.1 : ℝ)).mul_const (y ^ m.2.2.1)).mul_const (z ^ m.2.2.2)).add ih
    simp only [ev_cons]
    refine h.congr_deriv ?_
    rw [show dx (m :: p) = (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2) :: dx p from rfl, ev_cons]; push_cast; ring

theorem hasDerivAt_y (p : Pol) (x y z : ℝ) : HasDerivAt (fun t => ev p x t z) (ev (dy p) x y z) y := by
  induction p with
  | nil => simpa [ev, dy] using hasDerivAt_const y (0 : ℝ)
  | cons m p ih =>
    have h := (((hasDerivAt_pow m.2.2.1 y).const_mul ((m.1 : ℝ) * x ^ m.2.1)).mul_const (z ^ m.2.2.2)).add ih
    simp only [ev_cons]
    refine h.congr_deriv ?_
    rw [show dy (m :: p) = (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2) :: dy p from rfl, ev_cons]; push_cast; ring

theorem hasDerivAt_z (p : Pol) (x y z : ℝ) : HasDerivAt (fun t => ev p x y t) (ev (dz p) x y z) z := by
  induction p with
  | nil => simpa [ev, dz] using hasDerivAt_const z (0 : ℝ)
  | cons m p ih =>
    have h := ((hasDerivAt_pow m.2.2.2 z).const_mul ((m.1 : ℝ) * x ^ m.2.1 * y ^ m.2.2.1)).add ih
    simp only [ev_cons]
    refine h.congr_deriv ?_
    rw [show dz (m :: p) = (m.1 * m.2.2.2, m.2.1, m.2.2.1, m.2.2.2 - 1) :: dz p from rfl, ev_cons]; push_cast; ring

/-- The Laplacian of a function of three variables. -/
def laplace (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  deriv (deriv fun t => f t y z) x + deriv (deriv fun t => f x t z) y + deriv (deriv fun t => f x y t) z

theorem laplace_ev (p : Pol) (x y z : ℝ) : laplace (ev p) x y z = ev (dx (dx p)) x y z + ev (dy (dy p)) x y z + ev (dz (dz p)) x y z := by
  have h1 : (deriv fun t => ev p t y z) = fun t => ev (dx p) t y z := funext fun t => (hasDerivAt_x p t y z).deriv
  have h2 : (deriv fun t => ev p x t z) = fun t => ev (dy p) x t z := funext fun t => (hasDerivAt_y p x t z).deriv
  have h3 : (deriv fun t => ev p x y t) = fun t => ev (dz p) x y t := funext fun t => (hasDerivAt_z p x y t).deriv
  rw [laplace, h1, h2, h3, (hasDerivAt_x _ x y z).deriv, (hasDerivAt_y _ x y z).deriv, (hasDerivAt_z _ x y z).deriv]

/-- The blocked mode of degree 3, `xyz`. -/
def mode3 : Pol := [(1, 1, 1, 1)]
/-- Degree 7. -/
def mode7 : Pol := [(-3, 5, 1, 1), (-3, 1, 5, 1), (-3, 1, 1, 5), (5, 3, 3, 1), (5, 3, 1, 3), (5, 1, 3, 3)]
/-- Degree 9. -/
def mode9 : Pol := [(6, 7, 1, 1), (6, 1, 7, 1), (6, 1, 1, 7), (-21, 5, 3, 1), (-21, 5, 1, 3), (-21, 3, 5, 1), (-21, 3, 1, 5), (-21, 1, 5, 3), (-21, 1, 3, 5), (140, 3, 3, 3)]
/-- Degree 11. -/
def mode11 : Pol := [(5, 9, 1, 1), (5, 1, 9, 1), (5, 1, 1, 9), (-30, 7, 3, 1), (-30, 7, 1, 3), (-30, 3, 7, 1), (-30, 3, 1, 7), (-30, 1, 7, 3), (-30, 1, 3, 7), (63, 5, 5, 1),
  (63, 5, 1, 5), (63, 1, 5, 5)]

/-- **Four of the seven are open along `(1, 1, 1)`**: at degrees 3, 7, 9 and 11, harmonic, flipping in `z → −z` and not in `x ↔ y`, zero at the contact `(1, 1, 0)`, and with
the values 1, 6, 32 and 24 at `(1, 1, 1)`. -/
theorem open_along_111 : ∀ q ∈ [(mode3, 3, (1 : ℝ)), (mode7, 7, 6), (mode9, 9, 32), (mode11, 11, 24)],
    (∀ m ∈ q.1, m.2.1 + m.2.2.1 + m.2.2.2 = q.2.1) ∧ (∀ x y z, laplace (ev q.1) x y z = 0) ∧ (∀ x y z, ev q.1 x y (-z) = -ev q.1 x y z) ∧
      (∀ x y z, ev q.1 y x z = ev q.1 x y z) ∧ ev q.1 1 1 0 = 0 ∧ ev q.1 1 1 1 = q.2.2 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_, ?_, ?_⟩
    · rw [laplace_ev]; simp [ev, dx, dy, dz, mode3]
    · simp only [ev, mode3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    · simp only [ev, mode3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    · simp [ev, mode3]
    · simp [ev, mode3]
  · refine ⟨by decide, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_, ?_, ?_⟩
    · rw [laplace_ev]; simp [ev, dx, dy, dz, mode7]; ring
    · simp [ev, mode7]; ring
    · simp [ev, mode7]; ring
    · simp [ev, mode7]
    · simp [ev, mode7]; norm_num
  · refine ⟨by decide, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_, ?_, ?_⟩
    · rw [laplace_ev]; simp [ev, dx, dy, dz, mode9]; ring
    · simp [ev, mode9]; ring
    · simp [ev, mode9]; ring
    · simp [ev, mode9]
    · simp [ev, mode9]; norm_num
  · refine ⟨by decide, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_, ?_, ?_⟩
    · rw [laplace_ev]; simp [ev, dx, dy, dz, mode11]; ring
    · simp [ev, mode11]; ring
    · simp [ev, mode11]; ring
    · simp [ev, mode11]
    · simp [ev, mode11]; norm_num

end RH.SeedShell

end
