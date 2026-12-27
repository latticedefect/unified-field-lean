import Vendor.Whole.Dec26.GrassmannCluster.Seam
import Vendor.Whole.Dec25.AbcStacking.ColourStack

/-!
# The eight of `E₈` are three colours and time, each with a sign; triality turns the colours; four of them are time

Tom, 2026-12-27: "8d should be 6 each color + and _ and time + and -", "4d is the projection into time".

**Used by name.** Lisi's triality `RH.LisiTriality.tri` on doubled `E₈` coordinates, block diagonal on the two `D₄` of
`D₄ ⊕ D₄ ⊂ E₈` (coordinates `0–3` and `4–7`), acting on the star basis `bas1`, `bas2` of each by the leg rotation `ρ4` of the
`Gr(3, 6)` star seed (`RH.GrassmannCluster.lisi_tri_eq_rot2`, `tri_bas1`, `tri_bas2`, `gram_bas1`, `orth_bas`, `bas_roots`);
the glue `E₈ / (D₄ ⊕ D₄) = (ℤ/2)²` that triality turns (`glueClass_eq_zero_iff`, `glueClass_tri`); `triQ` on `ℚ⁸`. The
colour crystal of `RH.ColourStack`: time along `(1, 1, 1)`, `height x` the `(111)` layer, `colour x` its triality.

**New here.** Signs `σ = +, −` are the two `D₄` (`σ = 0, 1`). In each, the three legs of the star are the three colours
(`colour σ c`), the centre is the node (`node σ`), and `time σ = 2 · node σ + (colour σ 0 + colour σ 1 + colour σ 2)`.
* **`eight`**: the eight vectors `time σ`, `colour σ c` are roots of `E₈`, mutually orthogonal (`frame_dot`); triality fixes
  `time σ` and sends `colour σ c` to `colour σ (c + 1)` (`tri_frame`). So `ℚ⁸` is three colour planes
  `C_c = ⟨colour + c, colour − c⟩` and one time plane `T = ⟨time +, time −⟩`, orthogonal, each spanned by two orthogonal
  roots, with `t(C_c) = C_{c+1}` and `t = 1` on `T`.
* **`node_eq`**: the star's centre is `node σ = (time σ − white σ)/2`: its shadow on the colours is along `(1, 1, 1)`
  (`white σ`), the time of `RH.ColourStack`. **`lift_dot_node`**, **`lift_dot_time`**: a colour displacement `x ∈ ℤ³` of the
  crystal, put in `E₈` as `Σ x_c colour σ c` (`lift`), pairs with the node as `−8 · height x`, its `(111)` layer, and with
  `time σ` as `0`; triality moves it to the cyclic shift of `x` (`tri_lift`), which keeps its layer and its colour
  (`height_shift`, `colour_shift`).
* **`star_basis`**: the integer combinations of the eight `node σ`, `colour σ c` are exactly `D₄ ⊕ D₄`.
* **The projection.** `avg x = (x + t x + t² x)/3`, the average over triality, is the orthogonal projection of `ℚ⁸` onto the
  four directions `time +`, `time −`, `white +`, `white −` (**`avg_eq`**, `avg_idem`, `avg_time`, `avg_white`): the node's time
  and the `(111)` time of the colours, each with its sign. It sends every colour to a third of the `(111)` axis
  (**`avg_colour`**). Its kernel, the colour charge, is turned by triality through `120°` (**`charge_turn`**:
  `⟨x, t x⟩ = −½ |x|²` and `|t x| = |x|`).

**Test for triviality.** `eight` is the star basis of `lisi_tri_eq_rot2` with each centre moved by its legs: the moved centre
is orthogonal to the legs because the centre meets each leg with `−4` and the legs have norm `8`. That makes the frame
orthogonal, which the star basis was not (`node_dot_colour`); the centre was already fixed by triality (`tri_node`). The projection is the average of a group of order three, so
it is a projection with kernel the sum of its nontrivial eigenspaces; what is computed is that its image is these four
roots' directions and that it sends each colour onto `(1, 1, 1)`. `lift_dot_node` says the node measures the `(111)` height of
`RH.ColourStack`: the join between the crystal's colours and the star's.

**What is a reading and not proved.** That `colour` is the colour of physics and `time` its time. `E₈` here is positive
definite, so this time is Euclidean (Wick-rotated); the Lorentzian sign enters with `U` in `E₈ ⊕ U` (rank 10, signature
`(9, 1)`). That observed spacetime is the image of `avg`: Tom's "4d is the projection into time" read as the triality average.
The other candidate, the icosian fold of `E₈` onto four dimensions, is not stated here.
-/

set_option autoImplicit false

namespace RH.ColourTime

open Matrix RH.GrassmannCluster RH.LisiTriality RH.GluedGenus RH.E8Anisotropy

/-! ## 1. Three colours and time, each with a sign -/

/-- The star basis of the `D₄` of sign `σ`: `σ = 0` is `+` (coordinates `0–3`), `σ = 1` is `−` (coordinates `4–7`). -/
def star (σ : Fin 2) : Fin 4 → Fin 8 → ℤ := ![bas1, bas2] σ

/-- The colour `c` of sign `σ`: leg `c + 1` of the star. -/
def colour (σ : Fin 2) (c : Fin 3) : Fin 8 → ℤ := star σ c.succ

/-- The node of sign `σ`: the centre of the star. -/
def node (σ : Fin 2) : Fin 8 → ℤ := star σ 0

/-- The three colours of sign `σ` together: the direction `(1, 1, 1)`. -/
def white (σ : Fin 2) : Fin 8 → ℤ := colour σ 0 + colour σ 1 + colour σ 2

/-- Time of sign `σ`: the node moved by its three legs, `2 · node + white`. -/
def time (σ : Fin 2) : Fin 8 → ℤ := 2 • node σ + white σ

/-- The frame: time, then the three colours. -/
def frame (σ : Fin 2) : Fin 4 → Fin 8 → ℤ := ![time σ, colour σ 0, colour σ 1, colour σ 2]

theorem time_zero : time 0 = ![-2, 0, 0, -2, 0, 0, 0, 0] := by decide
theorem time_one : time 1 = ![0, 0, 0, 0, 0, -2, 2, 0] := by decide
theorem white_zero : white 0 = ![2, 0, 4, -2, 0, 0, 0, 0] := by decide
theorem white_one : white 1 = ![0, 0, 0, 0, 0, 2, 2, -4] := by decide

/-- The eight are roots of `E₈` (doubled coordinates, norm `8`). -/
theorem frame_roots (σ : Fin 2) (i : Fin 4) : frame σ i ∈ e8ShellDbl 1 := by
  rw [mem_e8ShellDbl]
  fin_cases σ <;> fin_cases i <;> decide

/-- The eight are mutually orthogonal. -/
theorem frame_dot (σ τ : Fin 2) (i j : Fin 4) :
    frame σ i ⬝ᵥ frame τ j = if σ = τ ∧ i = j then 8 else 0 := by
  fin_cases σ <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;> decide

/-- Triality permutes the frame by the leg rotation `ρ4` of the `D₄` diagram: time fixed, the colours turned. -/
theorem tri_frame (σ : Fin 2) (i : Fin 4) : tri (frame σ i) = frame σ (ρ4 i) := by
  fin_cases σ <;> fin_cases i <;> decide

theorem tri_time (σ : Fin 2) : tri (time σ) = time σ := tri_frame σ 0

theorem tri_colour (σ : Fin 2) (c : Fin 3) : tri (colour σ c) = colour σ (c + 1) := by
  fin_cases σ <;> fin_cases c <;> decide

theorem tri_node (σ : Fin 2) : tri (node σ) = node σ := by
  fin_cases σ <;> decide

theorem tri_white (σ : Fin 2) : tri (white σ) = white σ := by
  fin_cases σ <;> decide

/-- **The eight of `E₈` are three colours and time, each with a sign.** The eight vectors `time σ`, `colour σ c` are
mutually orthogonal roots of `E₈`; triality fixes each `time σ` and sends `colour σ c` to `colour σ (c + 1)`. -/
theorem eight :
    (∀ σ i, frame σ i ∈ e8ShellDbl 1) ∧ (∀ σ τ i j, frame σ i ⬝ᵥ frame τ j = if σ = τ ∧ i = j then 8 else 0) ∧
    (∀ σ, tri (time σ) = time σ) ∧ (∀ σ c, tri (colour σ c) = colour σ (c + 1)) :=
  ⟨frame_roots, frame_dot, tri_time, tri_colour⟩

/-- **The node's shadow on the colours is `(1, 1, 1)`**: `2 · node = time − white`, with `time` orthogonal to every
colour. -/
theorem node_eq (σ : Fin 2) : 2 • node σ = time σ - white σ ∧ ∀ c, time σ ⬝ᵥ colour σ c = 0 := by
  refine ⟨by simp [time], fun c => ?_⟩
  fin_cases σ <;> fin_cases c <;> decide

/-- The node meets each colour of its sign with `−4`, and nothing of the other sign. -/
theorem node_dot_colour (σ τ : Fin 2) (c : Fin 3) : node σ ⬝ᵥ colour τ c = if σ = τ then -4 else 0 := by
  fin_cases σ <;> fin_cases τ <;> fin_cases c <;> decide

/-! ## 2. The star is a basis of `D₄ ⊕ D₄` -/

/-- **The nodes and colours span `D₄ ⊕ D₄` over `ℤ`**: every vector of `D₄ ⊕ D₄` is an integer combination of
`node σ`, `colour σ c`, and every such combination lies in `D₄ ⊕ D₄`. -/
theorem star_basis (y : Fin 8 → ℤ) :
    InD4D4 y ↔ ∃ k : Fin 2 → Fin 4 → ℤ, y = ∑ σ, ∑ i, k σ i • star σ i := by
  constructor
  · rintro ⟨he, h1, h2⟩
    have e0 := he 0
    have e1 := he 1
    have e2 := he 2
    have e3 := he 3
    have e4 := he 4
    have e5 := he 5
    have e6 := he 6
    have e7 := he 7
    refine ⟨![![-(y 0 + y 3) / 2, (y 2 - y 0 - y 3 - y 1) / 4, -y 3 / 2, (y 2 - y 0 - y 3 + y 1) / 4],
      ![(y 6 - y 5) / 2, (y 6 - y 5 - y 7 - y 4) / 4, y 6 / 2, (y 4 + y 6 - y 5 - y 7) / 4]], ?_⟩
    funext i
    fin_cases i <;>
      simp [Fin.sum_univ_two, Fin.sum_univ_four, star, bas1, bas2] <;> omega
  · rintro ⟨k, rfl⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, Fin.sum_univ_four, star, bas1, bas2]
    · simp [Fin.sum_univ_two, Fin.sum_univ_four, star, bas1, bas2]; omega
    · simp [Fin.sum_univ_two, Fin.sum_univ_four, star, bas1, bas2]; omega

/-! ## 3. The colour crystal: the node measures the `(111)` layer -/

/-- A colour displacement `x` of the crystal of `RH.ColourStack`, put in `E₈` in the colours of sign `σ`. -/
def lift (σ : Fin 2) (x : RH.ColourStack.Disp) : Fin 8 → ℤ := ∑ c, x c • colour σ c

/-- The cyclic shift of the three colour coordinates. -/
def shift (x : RH.ColourStack.Disp) : RH.ColourStack.Disp := ![x 2, x 0, x 1]

/-- **The node measures the `(111)` layer**: `⟨lift x, node⟩ = −4 (x₀ + x₁ + x₂) = −8 · height x` on the crystal. -/
theorem lift_dot_node (σ : Fin 2) (x : RH.ColourStack.Disp) :
    lift σ x ⬝ᵥ node σ = -4 * (x 0 + x 1 + x 2) := by
  fin_cases σ <;> simp [lift, Fin.sum_univ_three, colour, node, star, bas1, bas2, dotProduct, Fin.sum_univ_eight] <;> ring

theorem lift_dot_node_height (σ : Fin 2) {x : RH.ColourStack.Disp} (hx : RH.ColourStack.Fcc x) :
    lift σ x ⬝ᵥ node σ = -8 * RH.ColourStack.height x := by
  rw [lift_dot_node, ← RH.ColourStack.two_height hx]
  ring

/-- Colour displacements are orthogonal to time. -/
theorem lift_dot_time (σ : Fin 2) (x : RH.ColourStack.Disp) : lift σ x ⬝ᵥ time σ = 0 := by
  fin_cases σ <;> simp [lift, Fin.sum_univ_three, colour, time, node, white, star, bas1, bas2, dotProduct,
    Fin.sum_univ_eight]

/-- **Triality is the cyclic shift of the colours of a displacement.** -/
theorem tri_lift (σ : Fin 2) (x : RH.ColourStack.Disp) : tri (lift σ x) = lift σ (shift x) := by
  funext i
  fin_cases σ <;> fin_cases i <;>
    simp [tri, triNum, lift, shift, Fin.sum_univ_three, colour, star, bas1, bas2] <;> omega

theorem height_shift (x : RH.ColourStack.Disp) : RH.ColourStack.height (shift x) = RH.ColourStack.height x := by
  simp only [RH.ColourStack.height, shift]
  simp
  omega

/-- The cyclic shift keeps the colour (the triality of `RH.ColourStack`). -/
theorem colour_shift (x : RH.ColourStack.Disp) : RH.ColourStack.colour (shift x) = RH.ColourStack.colour x := by
  simp only [RH.ColourStack.colour, RH.ColourStack.plane, shift]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨x 0 - x 1, by simp; ring⟩

/-! ## 4. The projection into time -/

/-- Lisi's triality on `ℚ⁸`, three times, is the identity. -/
theorem triQ_cube (x : Fin 8 → ℚ) : triQ (triQ (triQ x)) = x := by
  funext i
  fin_cases i <;> simp [triQ] <;> ring

/-- The dot product on `ℚ⁸`. -/
def dotQ (x y : Fin 8 → ℚ) : ℚ := ∑ i, x i * y i

/-- Triality keeps the dot product. -/
theorem dotQ_triQ (x y : Fin 8 → ℚ) : dotQ (triQ x) (triQ y) = dotQ x y := by
  simp [dotQ, triQ, Fin.sum_univ_eight]
  ring

/-- The average over triality. -/
def avg (x : Fin 8 → ℚ) : Fin 8 → ℚ := fun i => (x i + triQ x i + triQ (triQ x) i) / 3

/-- Time and white over `ℚ`. -/
def timeQ (σ : Fin 2) : Fin 8 → ℚ := fun i => (time σ i : ℚ)
def whiteQ (σ : Fin 2) : Fin 8 → ℚ := fun i => (white σ i : ℚ)
def colourQ (σ : Fin 2) (c : Fin 3) : Fin 8 → ℚ := fun i => (colour σ c i : ℚ)

theorem timeQ_zero : timeQ 0 = ![-2, 0, 0, -2, 0, 0, 0, 0] := by
  funext i; fin_cases i <;> simp [timeQ, time_zero]
theorem timeQ_one : timeQ 1 = ![0, 0, 0, 0, 0, -2, 2, 0] := by
  funext i; fin_cases i <;> simp [timeQ, time_one]
theorem whiteQ_zero : whiteQ 0 = ![2, 0, 4, -2, 0, 0, 0, 0] := by
  funext i; fin_cases i <;> simp [whiteQ, white_zero]
theorem whiteQ_one : whiteQ 1 = ![0, 0, 0, 0, 0, 2, 2, -4] := by
  funext i; fin_cases i <;> simp [whiteQ, white_one]

/-- **The average over triality is the orthogonal projection onto the four time directions** `time ±` and `white ±`. -/
theorem avg_eq (x : Fin 8 → ℚ) :
    avg x = fun i => dotQ x (timeQ 0) / 8 * timeQ 0 i + dotQ x (timeQ 1) / 8 * timeQ 1 i +
      dotQ x (whiteQ 0) / 24 * whiteQ 0 i + dotQ x (whiteQ 1) / 24 * whiteQ 1 i := by
  rw [timeQ_zero, timeQ_one, whiteQ_zero, whiteQ_one]
  funext i
  fin_cases i <;> simp [avg, triQ, dotQ, Fin.sum_univ_eight] <;> ring

theorem avg_idem (x : Fin 8 → ℚ) : avg (avg x) = avg x := by
  funext i
  fin_cases i <;> simp [avg, triQ] <;> ring

theorem avg_time (σ : Fin 2) : avg (timeQ σ) = timeQ σ := by
  fin_cases σ
  · show avg (timeQ 0) = timeQ 0
    rw [timeQ_zero]; funext i; fin_cases i <;> simp [avg, triQ] <;> norm_num
  · show avg (timeQ 1) = timeQ 1
    rw [timeQ_one]; funext i; fin_cases i <;> simp [avg, triQ] <;> norm_num

theorem avg_white (σ : Fin 2) : avg (whiteQ σ) = whiteQ σ := by
  fin_cases σ
  · show avg (whiteQ 0) = whiteQ 0
    rw [whiteQ_zero]; funext i; fin_cases i <;> simp [avg, triQ] <;> norm_num
  · show avg (whiteQ 1) = whiteQ 1
    rw [whiteQ_one]; funext i; fin_cases i <;> simp [avg, triQ] <;> norm_num

/-- **Every colour projects to a third of the `(111)` axis.** -/
theorem avg_colour (σ : Fin 2) (c : Fin 3) : avg (colourQ σ c) = fun i => whiteQ σ i / 3 := by
  fin_cases σ <;> fin_cases c <;>
    · funext i
      fin_cases i <;> simp [avg, triQ, colourQ, whiteQ, white, colour, star, bas1, bas2] <;> norm_num

/-- **Triality turns the colour charge through `120°`**: on the kernel of the projection, `⟨x, t x⟩ = −½ |x|²`, and `t`
keeps `|x|`. -/
theorem charge_turn (x : Fin 8 → ℚ) (h : avg x = 0) :
    dotQ x (triQ x) = -(1 / 2) * dotQ x x ∧ dotQ (triQ x) (triQ x) = dotQ x x := by
  refine ⟨?_, dotQ_triQ x x⟩
  have h3 : ∀ i, x i + triQ x i + triQ (triQ x) i = 0 := fun i => by
    have := congrFun h i
    simp only [avg, Pi.zero_apply] at this
    linarith
  have hsum : dotQ x (fun i => x i + triQ x i + triQ (triQ x) i) = 0 := by simp [dotQ, h3]
  have hsplit : dotQ x (fun i => x i + triQ x i + triQ (triQ x) i) =
      dotQ x x + dotQ x (triQ x) + dotQ x (triQ (triQ x)) := by
    simp only [dotQ, mul_add, Finset.sum_add_distrib]
  have hsym : dotQ x (triQ (triQ x)) = dotQ x (triQ x) := by
    simp [dotQ, triQ, Fin.sum_univ_eight]
    ring
  linarith

/-- **The projection into time.** The triality average is a projection of `ℚ⁸`; it fixes `time ±` and `white ±` and maps
every vector into their span, orthogonally; it sends each colour to a third of the `(111)` axis; on its kernel triality is
the turn by `120°`. -/
theorem four_of_time :
    (∀ x, avg (avg x) = avg x) ∧ (∀ σ, avg (timeQ σ) = timeQ σ ∧ avg (whiteQ σ) = whiteQ σ) ∧
    (∀ x, avg x = fun i => dotQ x (timeQ 0) / 8 * timeQ 0 i + dotQ x (timeQ 1) / 8 * timeQ 1 i +
      dotQ x (whiteQ 0) / 24 * whiteQ 0 i + dotQ x (whiteQ 1) / 24 * whiteQ 1 i) ∧
    (∀ σ c, avg (colourQ σ c) = fun i => whiteQ σ i / 3) ∧
    (∀ x, avg x = 0 → dotQ x (triQ x) = -(1 / 2) * dotQ x x) :=
  ⟨avg_idem, fun σ => ⟨avg_time σ, avg_white σ⟩, avg_eq, avg_colour, fun x h => (charge_turn x h).1⟩

end RH.ColourTime

#print axioms RH.ColourTime.eight
#print axioms RH.ColourTime.node_eq
#print axioms RH.ColourTime.node_dot_colour
#print axioms RH.ColourTime.star_basis
#print axioms RH.ColourTime.lift_dot_node_height
#print axioms RH.ColourTime.lift_dot_time
#print axioms RH.ColourTime.tri_lift
#print axioms RH.ColourTime.height_shift
#print axioms RH.ColourTime.colour_shift
#print axioms RH.ColourTime.avg_eq
#print axioms RH.ColourTime.avg_colour
#print axioms RH.ColourTime.charge_turn
#print axioms RH.ColourTime.four_of_time
