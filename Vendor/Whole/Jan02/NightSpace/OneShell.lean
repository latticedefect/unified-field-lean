import Vendor.Nov01.E8Fold

/-!
# One shell of the shadow looks the same in all directions

**In plain words.** The 240 roots of `E₈` cast a shadow on a space of four dimensions: two shells of 120 points. Take one shell, and a direction. Measure the 120 points along that direction, square or take the fourth power, and add. The sum does not depend on the direction. So up to the fourth power one shell alone shows no preferred direction.

* **`second`**: for a shell of squared radius `r² = 1 ± t/5`: `Σ ⟨x, u⟩² = 30 r² |u|²`.
* **`fourth`**: `Σ ⟨x, u⟩⁴ = 15 r⁴ |u|⁴`.
* **`square_law`**: for every `u` in the shadow, `60 Σ ⟨x, u⟩⁴ = (Σ ⟨x, u⟩²)²`.
* Here `t = √5` is the shadow and `t = −√5` the space across it; the theorems hold for both.
* **`no_direction`**: two directions of one length give the same two sums.

**What it teaches.** The whole of `E₈` is even in every direction of eight dimensions. Each shell by itself is even in every direction of four. A window that lets one shell through and not the other does not spoil that.

**What it is not.** Only the second and the fourth powers are here (the points of the 600-cell go on to the eleventh, which is classical and not proved here). It says nothing on the lattice of places, only on the one shell about a place.

**Triviality check.** The golden multiplication turns the eight coordinates of a root into four golden ones (`reads`); then the fourth power is one identity of a table of golden numbers (`table_out`, `table_in`), 35 entries, checked once.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.OneShell

open Matrix RH.Connect.E8Fold

/-! ## Golden numbers -/

/-- The product of `a + bλ` and `c + dλ`, where `λ² = 1 − λ`. -/
def gm (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- The value of `a + bλ`. -/
def ev (l : ℝ) (x : ℤ × ℤ) : ℝ := x.1 + x.2 * l

variable {l : ℝ}

theorem ev_add (x y : ℤ × ℤ) : ev l (x + y) = ev l x + ev l y := by simp [ev]; ring

theorem ev_zero : ev l 0 = 0 := by simp [ev]

theorem ev_gm (hl : l * l = 1 - l) (x y : ℤ × ℤ) : ev l (gm x y) = ev l x * ev l y := by
  simp only [ev, gm]; push_cast; linear_combination -((x.2 : ℝ) * y.2) * hl

/-- The four golden coordinates of a vector. -/
def four (v : V) : Fin 4 → ℤ × ℤ := ![(v 0, v 4 - v 5), (v 1 - v 4, -v 7), (v 2, v 4 - v 6), (v 3, v 4 - v 7)]

/-! ## The two shells and their tables -/

/-- The roots of one shell: `s = 0` the outer, `s = −2` the inner. -/
def shell (s : ℤ) : List V := roots.filter fun v => decide (ip v (goldE8 *ᵥ v) = s)

/-- The sums of products of two coordinates. -/
def two (L : List V) (i j : Fin 8) : ℤ := (L.map fun v => v i * v j).sum

/-- The sums of products of two golden coordinates, over a list of such fours. -/
def pairs (C : List (Fin 4 → ℤ × ℤ)) (i j : Fin 4) : ℤ × ℤ := (C.map fun c => gm (c i) (c j)).sum

/-- The sums of products of four golden coordinates. -/
def quads (C : List (Fin 4 → ℤ × ℤ)) (i j k m : Fin 4) : ℤ × ℤ := (C.map fun c => gm (gm (c i) (c j)) (gm (c k) (c m))).sum

/-- The outer shell, by the codes of its roots. -/
def codesOut : List ℕ := [
  266246023, 328994540, 333821349, 334192642, 334221203, 334223400, 334223569, 334223413, 334223582, 334225779, 334625633, 339452442, 402200959, 334223570, 334223583, 334225780, 334254341, 339452443,
  402200960, 334225949, 334254510, 334625803, 402201129, 402231887, 402603180, 407429989, 334256720, 334628013, 339454822, 339485580, 339856873, 407432199, 407460760, 407832053, 334658940, 339857042,
  402605559, 402634120, 407832222, 407834419, 407862980, 339887813, 407834432, 407865190, 407865359, 334658941, 339485750, 402234267, 402634121, 407460930, 407463127, 407862981, 402636487, 407863150,
  339887814, 407463140, 407865191, 339887983, 402636500, 339890180, 475840540, 413094220, 475842737, 407865529, 408267580, 475842906, 407867570, 413094233, 407867739, 408267593, 408269790, 413096599,
  413496453, 476244970, 481071779, 407865361, 407865530, 407896288, 475842907, 407867740, 407896301, 407898498, 413096600, 413125161, 475873678, 481071780, 407898667, 408269960, 408298521, 475873847,
  476245140, 476275898, 481102707, 481474000, 408300731, 413127540, 413498833, 413529591, 481104917, 481476210, 481504771, 413529760, 476278277, 481476379, 481504940, 481507137, 481507150, 413529761,
  476278278, 481105087, 481504941, 481507138, 481507307, 481507151, 481507320, 481509517, 481538078, 481909371, 486736180, 549484697]

/-- The inner shell. -/
def codesIn : List ℕ := [
  334254340, 334625634, 339452612, 334256707, 334628000, 339454809, 402203326, 334656561, 339483370, 339854663, 402203339, 334656574, 339483383, 402231900, 339854676, 402603193, 407430002, 334658771,
  402234097, 402605390, 339885434, 402633951, 339485749, 402234266, 407432368, 339885603, 407460929, 339887800, 402636317, 407463126, 402636330, 407463139, 407862993, 339857043, 402605560, 407432369,
  339885604, 407832223, 339887801, 402636318, 407834420, 339887970, 407463296, 407834589, 407865347, 402636331, 407834433, 407862994, 407463309, 407834602, 407863163, 402638697, 407465506, 407836799,
  339918741, 402667258, 407494067, 340290034, 403038551, 345116843, 470613877, 412692169, 475440686, 408236653, 413063462, 475811979, 407893921, 408265214, 413092023, 407867557, 407896118, 408267411,
  407867726, 407896287, 413094389, 407865373, 407896131, 408267424, 475842750, 407896300, 413094402, 475842919, 407898497, 475845116, 408298351, 413125160, 475873677, 407867727, 408267581, 413094390,
  408267594, 413094403, 475842920, 408269791, 475845117, 408298352, 413496454, 476244971, 413096769, 475845286, 413125330, 413496623, 481071949, 408300718, 413127527, 475876044, 413498820, 476247337,
  481074146, 413527381, 475876057, 476247350, 481074159, 413527394, 476275911, 481102720, 481474013, 476278108, 481105086, 481476380]

/-- Four golden numbers from eight whole ones. -/
def mk (a b c d e f g h : ℤ) : Fin 4 → ℤ × ℤ := ![(a, b), (c, d), (e, f), (g, h)]

set_option maxHeartbeats 2000000 in
/-- The golden coordinates of the outer shell. -/
def foursOut : List (Fin 4 → ℤ × ℤ) := [
  mk (-2) (-1) 2 2 (-4) (-2) (-6) (-3), mk (-2) (-1) 2 1 (-4) (-2) (-6) (-4), mk (-2) (-1) 2 1 (-4) (-3) (-6) (-4), mk (-2) (-2) 2 1 (-4) (-3) (-6) (-4),
  mk (-2) (-1) 1 1 (-4) (-2) (-6) (-3), mk (-2) (-1) 1 1 (-4) (-2) (-5) (-3), mk (-2) (-1) 1 1 (-3) (-2) (-5) (-3), mk (-2) (-1) 2 1 (-4) (-2) (-5) (-3),
  mk (-2) (-1) 2 1 (-3) (-2) (-5) (-3), mk (-2) (-1) 2 1 (-3) (-2) (-4) (-3), mk (-2) (-1) 1 1 (-3) (-1) (-4) (-2), mk (-2) (-1) 1 1 (-3) (-2) (-4) (-2),
  mk (-2) (-1) 1 0 (-3) (-2) (-4) (-3), mk (-1) (-1) 1 1 (-3) (-2) (-5) (-3), mk (-1) (-1) 2 1 (-3) (-2) (-5) (-3), mk (-1) (-1) 2 1 (-3) (-2) (-4) (-3),
  mk (-1) 0 1 1 (-3) (-1) (-4) (-2), mk (-1) (-1) 1 1 (-3) (-2) (-4) (-2), mk (-1) (-1) 1 0 (-3) (-2) (-4) (-3), mk (-1) (-1) 2 1 (-2) (-2) (-4) (-3),
  mk (-1) 0 1 1 (-2) (-1) (-4) (-2), mk (-1) (-1) 1 1 (-2) (-1) (-4) (-2), mk (-1) (-1) 1 0 (-2) (-2) (-4) (-3), mk (-1) 0 0 0 (-2) (-1) (-3) (-2),
  mk (-1) (-1) 0 0 (-2) (-1) (-3) (-2), mk (-1) (-1) 0 0 (-2) (-2) (-3) (-2), mk (-1) 0 2 1 (-2) (-1) (-3) (-2), mk (-1) (-1) 2 1 (-2) (-1) (-3) (-2),
  mk (-1) (-1) 2 1 (-2) (-2) (-3) (-2), mk (-1) 0 1 1 (-2) (-1) (-2) (-1), mk (-1) (-1) 1 1 (-2) (-1) (-2) (-1), mk (-1) (-1) 1 0 (-2) (-2) (-2) (-2),
  mk (-1) 0 0 0 (-2) (-1) (-2) (-1), mk (-1) (-1) 0 0 (-2) (-1) (-2) (-1), mk (-1) 0 1 1 (-1) 0 (-2) (-1), mk (-1) (-1) 1 1 (-1) (-1) (-2) (-1),
  mk (-1) (-1) 1 0 (-1) (-1) (-2) (-2), mk (-1) 0 0 0 (-1) 0 (-2) (-1), mk (-1) (-1) 0 0 (-1) (-1) (-2) (-1), mk (-1) (-1) 0 0 (-1) (-1) (-1) (-1),
  mk (-1) 0 (-1) 0 (-1) 0 (-1) 0, mk (-1) 0 1 1 (-1) 0 (-1) 0, mk (-1) (-1) 1 0 (-1) (-1) (-1) (-1), mk (-1) 0 0 0 (-1) 0 0 0, mk (-1) 0 0 0 0 0 0 0,
  mk 0 0 1 1 (-1) 0 (-2) (-1), mk 0 0 1 1 (-1) (-1) (-2) (-1), mk 0 0 1 0 (-1) (-1) (-2) (-2), mk 0 0 0 0 (-1) 0 (-2) (-1), mk 0 0 0 0 (-1) (-1) (-2) (-1),
  mk 0 0 0 0 (-1) (-1) (-1) (-1), mk 0 0 (-1) 0 (-1) 0 (-1) 0, mk 0 0 0 0 0 0 (-1) (-1), mk 0 0 (-1) 0 0 0 (-1) 0, mk 0 0 1 1 (-1) 0 (-1) 0,
  mk 0 0 1 0 (-1) (-1) (-1) (-1), mk 0 0 0 0 (-1) 0 0 0, mk 0 0 1 1 0 0 (-1) 0, mk 0 0 1 0 0 0 (-1) (-1), mk 0 0 1 1 0 0 0 0,
  mk 0 0 (-1) (-1) 0 0 0 0, mk 0 0 (-1) 0 0 0 1 1, mk 0 0 (-1) (-1) 0 0 1 0, mk 0 0 0 0 1 0 0 0, mk 0 0 (-1) 0 1 1 1 1,
  mk 0 0 (-1) (-1) 1 0 1 0, mk 0 0 1 0 0 0 1 0, mk 0 0 0 0 0 0 1 1, mk 0 0 1 0 1 0 1 0, mk 0 0 0 0 1 1 1 1,
  mk 0 0 0 0 1 1 2 1, mk 0 0 0 0 1 0 2 1, mk 0 0 (-1) 0 1 1 2 2, mk 0 0 (-1) (-1) 1 1 2 1, mk 0 0 (-1) (-1) 1 0 2 1,
  mk 1 0 0 0 0 0 0 0, mk 1 0 0 0 1 0 0 0, mk 1 1 (-1) 0 1 1 1 1, mk 1 0 (-1) (-1) 1 0 1 0, mk 1 0 1 0 1 0 1 0,
  mk 1 1 0 0 1 1 1 1, mk 1 1 0 0 1 1 2 1, mk 1 0 0 0 1 0 2 1, mk 1 1 (-1) 0 1 1 2 2, mk 1 1 (-1) (-1) 1 1 2 1,
  mk 1 0 (-1) (-1) 1 0 2 1, mk 1 1 0 0 2 1 2 1, mk 1 0 0 0 2 1 2 1, mk 1 1 (-1) 0 2 2 2 2, mk 1 1 (-1) (-1) 2 1 2 1,
  mk 1 0 (-1) (-1) 2 1 2 1, mk 1 1 (-2) (-1) 2 2 3 2, mk 1 1 (-2) (-1) 2 1 3 2, mk 1 0 (-2) (-1) 2 1 3 2, mk 1 1 0 0 2 2 3 2,
  mk 1 1 0 0 2 1 3 2, mk 1 0 0 0 2 1 3 2, mk 1 1 (-1) 0 2 2 4 3, mk 1 1 (-1) (-1) 2 1 4 2, mk 1 0 (-1) (-1) 2 1 4 2,
  mk 1 1 (-2) (-1) 2 2 4 3, mk 1 1 (-1) 0 3 2 4 3, mk 1 1 (-1) (-1) 3 2 4 2, mk 1 0 (-1) (-1) 3 1 4 2, mk 1 1 (-2) (-1) 3 2 4 3,
  mk 1 1 (-2) (-1) 3 2 5 3, mk 1 1 (-1) (-1) 3 2 5 3, mk 2 1 (-1) 0 3 2 4 3, mk 2 1 (-1) (-1) 3 2 4 2, mk 2 1 (-1) (-1) 3 1 4 2,
  mk 2 1 (-2) (-1) 3 2 4 3, mk 2 1 (-2) (-1) 3 2 5 3, mk 2 1 (-2) (-1) 4 2 5 3, mk 2 1 (-1) (-1) 3 2 5 3, mk 2 1 (-1) (-1) 4 2 5 3,
  mk 2 1 (-1) (-1) 4 2 6 3, mk 2 2 (-2) (-1) 4 3 6 4, mk 2 1 (-2) (-1) 4 3 6 4, mk 2 1 (-2) (-1) 4 2 6 4, mk 2 1 (-2) (-2) 4 2 6 3]

set_option maxHeartbeats 2000000 in
/-- The golden coordinates of the inner shell. -/
def foursIn : List (Fin 4 → ℤ × ℤ) := [
  mk (-2) 0 1 1 (-3) (-1) (-4) (-2), mk (-1) (-1) 1 1 (-3) (-1) (-4) (-2), mk (-1) (-1) 1 1 (-2) (-2) (-4) (-2), mk (-1) 0 1 1 (-2) (-1) (-3) (-2),
  mk (-1) (-1) 1 1 (-2) (-1) (-3) (-2), mk (-1) (-1) 1 1 (-2) (-2) (-3) (-2), mk (-1) (-1) 1 0 (-2) (-2) (-3) (-3), mk (-1) 0 0 1 (-2) 0 (-3) (-1),
  mk (-1) 0 0 1 (-2) (-1) (-3) (-1), mk (-1) (-1) 0 1 (-2) (-1) (-3) (-1), mk (-1) (-1) 2 0 (-2) (-2) (-3) (-3), mk (-1) 0 1 1 (-2) 0 (-3) (-1),
  mk (-1) 0 1 1 (-2) (-1) (-3) (-1), mk (-1) 0 1 0 (-2) (-1) (-3) (-2), mk (-1) (-1) 1 1 (-2) (-1) (-3) (-1), mk (-1) (-1) 1 0 (-2) (-1) (-3) (-2),
  mk (-1) (-1) 1 0 (-2) (-2) (-3) (-2), mk (-1) 0 1 1 (-2) 0 (-2) (-1), mk (-1) 0 1 0 (-2) (-1) (-2) (-2), mk (-1) (-1) 1 0 (-2) (-1) (-2) (-2),
  mk (-1) 0 0 1 (-2) 0 (-2) 0, mk (-1) 0 0 0 (-2) 0 (-2) (-1), mk (-1) 0 1 1 (-1) (-1) (-2) (-1), mk (-1) 0 1 0 (-1) (-1) (-2) (-2), mk (-1) (-1) 1 0 (-1) (-2) (-2) (-2),
  mk (-1) 0 0 1 (-1) 0 (-2) 0, mk (-1) 0 0 0 (-1) (-1) (-2) (-1), mk (-1) 0 0 1 (-1) 0 (-1) 0, mk (-1) 0 0 0 (-1) 0 (-1) (-1), mk (-1) 0 0 0 (-1) (-1) (-1) (-1),
  mk (-1) 0 1 0 (-1) 0 (-1) (-1), mk (-1) 0 1 0 (-1) (-1) (-1) (-1), mk (-1) 0 0 0 (-1) 0 (-1) 0, mk 0 (-1) 1 1 (-1) (-1) (-2) (-1), mk 0 (-1) 1 0 (-1) (-1) (-2) (-2),
  mk 0 (-1) 1 0 (-1) (-2) (-2) (-2), mk 0 0 0 1 (-1) 0 (-2) 0, mk 0 (-1) 0 0 (-1) (-1) (-2) (-1), mk 0 0 0 1 (-1) 0 (-1) 0, mk 0 0 0 0 (-1) 0 (-1) (-1),
  mk 0 (-1) 0 0 (-1) (-1) (-1) (-1), mk 0 0 0 1 0 0 (-1) 0, mk 0 0 0 0 0 (-1) (-1) (-1), mk 0 (-1) 0 0 0 (-1) (-1) (-1), mk 0 0 (-1) 0 0 0 0 0,
  mk 0 0 1 0 (-1) 0 (-1) (-1), mk 0 (-1) 1 0 (-1) (-1) (-1) (-1), mk 0 0 0 0 (-1) 0 (-1) 0, mk 0 0 1 0 0 (-1) (-1) (-1), mk 0 (-1) 1 0 0 (-1) (-1) (-1),
  mk 0 0 0 0 0 0 (-1) 0, mk 0 0 1 0 0 0 0 (-1), mk 0 0 1 0 0 (-1) 0 (-1), mk 0 (-1) 1 0 0 (-1) 0 (-1), mk 0 1 0 1 0 1 0 1,
  mk 0 1 0 0 0 1 0 0, mk 0 1 0 0 0 0 0 0, mk 0 0 0 1 0 1 0 1, mk 0 0 0 0 0 1 0 0, mk 0 0 0 1 0 0 0 1,
  mk 0 0 0 (-1) 0 0 0 (-1), mk 0 0 0 0 0 (-1) 0 0, mk 0 0 0 (-1) 0 (-1) 0 (-1), mk 0 (-1) 0 0 0 0 0 0, mk 0 (-1) 0 0 0 (-1) 0 0,
  mk 0 (-1) 0 (-1) 0 (-1) 0 (-1), mk 0 1 (-1) 0 0 1 0 1, mk 0 0 (-1) 0 0 1 0 1, mk 0 0 (-1) 0 0 0 0 1, mk 0 0 0 0 0 0 1 0,
  mk 0 1 (-1) 0 0 1 1 1, mk 0 0 (-1) 0 0 1 1 1, mk 0 0 0 0 1 0 1 0, mk 0 1 (-1) 0 1 1 1 1, mk 0 0 (-1) 0 1 0 1 1,
  mk 0 0 1 0 0 0 0 0, mk 0 1 0 0 0 1 1 1, mk 0 0 0 0 0 1 1 1, mk 0 0 0 (-1) 0 0 1 0, mk 0 1 0 0 1 1 1 1,
  mk 0 0 0 0 1 0 1 1, mk 0 0 0 (-1) 1 0 1 0, mk 0 1 0 0 1 1 2 1, mk 0 0 0 (-1) 1 0 2 0, mk 0 1 (-1) 0 1 2 2 2,
  mk 0 1 (-1) 0 1 1 2 2, mk 0 1 (-1) (-1) 1 1 2 1, mk 1 0 0 0 1 0 1 0, mk 1 0 (-1) 0 1 1 1 1, mk 1 0 (-1) 0 1 0 1 1,
  mk 1 0 0 0 1 1 1 1, mk 1 0 0 0 1 0 1 1, mk 1 0 0 (-1) 1 0 1 0, mk 1 0 0 0 1 1 2 1, mk 1 0 0 (-1) 1 0 2 0,
  mk 1 1 (-1) 0 1 2 2 2, mk 1 0 (-1) 0 1 1 2 2, mk 1 0 (-1) (-1) 1 1 2 1, mk 1 0 0 0 2 0 2 1, mk 1 0 0 (-1) 2 0 2 0,
  mk 1 1 (-1) 0 2 1 2 2, mk 1 0 (-1) 0 2 1 2 2, mk 1 0 (-1) (-1) 2 0 2 1, mk 1 1 (-1) 0 2 2 3 2, mk 1 1 (-1) 0 2 1 3 2,
  mk 1 1 (-1) (-1) 2 1 3 1, mk 1 0 (-1) 0 2 1 3 2, mk 1 0 (-1) (-1) 2 1 3 1, mk 1 0 (-1) (-1) 2 0 3 1, mk 1 1 (-2) 0 2 2 3 3,
  mk 1 1 0 (-1) 2 1 3 1, mk 1 0 0 (-1) 2 1 3 1, mk 1 0 0 (-1) 2 0 3 1, mk 1 1 (-1) 0 2 2 3 3, mk 1 1 (-1) (-1) 2 2 3 2,
  mk 1 1 (-1) (-1) 2 1 3 2, mk 1 0 (-1) (-1) 2 1 3 2, mk 1 1 (-1) (-1) 2 2 4 2, mk 1 1 (-1) (-1) 3 1 4 2, mk 2 0 (-1) (-1) 3 1 4 2]

def twoOut : Matrix (Fin 8) (Fin 8) ℤ := !![168, 216, 300, 432, 348, 252, 168, 84; 216, 336, 432, 648, 516, 384, 252, 120; 300, 432, 600, 864, 696, 516, 336, 168; 432, 648, 864, 1296, 1044, 780, 516, 252; 348, 516, 696, 1044, 864, 648, 432, 216; 252, 384, 516, 780, 648, 504, 336, 168; 168, 252, 336, 516, 432, 336, 240, 120; 84, 120, 168, 252, 216, 168, 120, 72]
def twoIn : Matrix (Fin 8) (Fin 8) ℤ := !![72, 84, 120, 168, 132, 108, 72, 36; 84, 144, 168, 252, 204, 156, 108, 60; 120, 168, 240, 336, 264, 204, 144, 72; 168, 252, 336, 504, 396, 300, 204, 108; 132, 204, 264, 396, 336, 252, 168, 84; 108, 156, 204, 300, 252, 216, 144, 72; 72, 108, 144, 204, 168, 144, 120, 60; 36, 60, 72, 108, 84, 72, 60, 48]
def pairsOut : Fin 4 → Fin 4 → ℤ × ℤ := ![![(240, 120), (-180, -120), (420, 240), (600, 360)], ![(-180, -120), (240, 120), (-360, -240), (-540, -360)], ![(420, 240), (-360, -240), (840, 480), (1200, 720)], ![(600, 360), (-540, -360), (1200, 720), (1800, 1080)]]
def pairsIn : Fin 4 → Fin 4 → ℤ × ℤ := ![![(120, 0), (-60, -60), (180, 60), (240, 120)], ![(-60, -60), (120, 0), (-120, -120), (-180, -180)], ![(180, 60), (-120, -120), (360, 120), (480, 240)], ![(240, 120), (-180, -180), (480, 240), (720, 360)]]

theorem codes_out : rootCodes.filter (fun c => decide (ip (decode c) (goldE8 *ᵥ decode c) = 0)) = codesOut := by decide +kernel
theorem codes_in : rootCodes.filter (fun c => decide (ip (decode c) (goldE8 *ᵥ decode c) = -2)) = codesIn := by decide +kernel

theorem shell_out : shell 0 = codesOut.map decode := by
  rw [shell, roots, List.filter_map, ← codes_out]; rfl
theorem shell_in : shell (-2) = codesIn.map decode := by
  rw [shell, roots, List.filter_map, ← codes_in]; rfl

theorem fours_out : codesOut.map (fun c => four (decode c)) = foursOut := by decide +kernel
theorem fours_in : codesIn.map (fun c => four (decode c)) = foursIn := by decide +kernel

theorem shell_fours_out : (shell 0).map four = foursOut := by rw [shell_out, List.map_map]; exact fours_out
theorem shell_fours_in : (shell (-2)).map four = foursIn := by rw [shell_in, List.map_map]; exact fours_in

/-- The table `M` holds the sums of products of two coordinates. -/
def TwoIs (C : List ℕ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Prop := (Matrix.of fun i j => two (C.map decode) i j) = M

instance (C : List ℕ) (M : Matrix (Fin 8) (Fin 8) ℤ) : Decidable (TwoIs C M) := by unfold TwoIs; infer_instance

/-- The table `N` holds the sums of products of two golden coordinates. -/
def PairsAre (C : List (Fin 4 → ℤ × ℤ)) (N : Fin 4 → Fin 4 → ℤ × ℤ) : Prop := ∀ i j, pairs C i j = N i j

instance (C : List (Fin 4 → ℤ × ℤ)) (N : Fin 4 → Fin 4 → ℤ × ℤ) : Decidable (PairsAre C N) := by unfold PairsAre; infer_instance

theorem twoIs_out : TwoIs codesOut twoOut := by decide +kernel
theorem twoIs_in : TwoIs codesIn twoIn := by decide +kernel
theorem two_out : ∀ i j, two (shell 0) i j = twoOut i j := by intro i j; rw [shell_out]; exact congrFun (congrFun twoIs_out i) j
theorem two_in : ∀ i j, two (shell (-2)) i j = twoIn i j := by intro i j; rw [shell_in]; exact congrFun (congrFun twoIs_in i) j
theorem twoOut_cartan : twoOut * cartanE8 = (36 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) + (12 : ℤ) • goldE8 := by decide +kernel
theorem twoIn_cartan : twoIn * cartanE8 = (24 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) + (-12 : ℤ) • goldE8 := by decide +kernel
theorem pairs_out : PairsAre foursOut pairsOut := by decide +kernel
theorem pairs_in : PairsAre foursIn pairsIn := by decide +kernel

/-- The law of the table at one entry. -/
def Entry (C : List (Fin 4 → ℤ × ℤ)) (N : Fin 4 → Fin 4 → ℤ × ℤ) (i j k m : Fin 4) : Prop :=
  180 • quads C i j k m = gm (N i j) (N k m) + gm (N i k) (N j m) + gm (N i m) (N j k)

instance (C : List (Fin 4 → ℤ × ℤ)) (N : Fin 4 → Fin 4 → ℤ × ℤ) (i j k m : Fin 4) : Decidable (Entry C N i j k m) := by unfold Entry; infer_instance

/-- The law at the sorted entries. -/
def Sorted (C : List (Fin 4 → ℤ × ℤ)) (N : Fin 4 → Fin 4 → ℤ × ℤ) : Prop := ∀ i j k m, i ≤ j → j ≤ k → k ≤ m → Entry C N i j k m

instance (C : List (Fin 4 → ℤ × ℤ)) (N : Fin 4 → Fin 4 → ℤ × ℤ) : Decidable (Sorted C N) := by unfold Sorted; infer_instance

theorem sorted_out : Sorted foursOut pairsOut := by decide +kernel
theorem sorted_in : Sorted foursIn pairsIn := by decide +kernel

theorem gm_comm (x y : ℤ × ℤ) : gm x y = gm y x := by
  simp only [gm, Prod.mk.injEq]; constructor <;> ring

theorem gm_swap (x y z w : ℤ × ℤ) : gm (gm x y) (gm z w) = gm (gm x z) (gm y w) := by
  simp only [gm, Prod.mk.injEq]; constructor <;> ring

/-- What holds at the sorted places and does not change when two neighbours are exchanged holds at all places. -/
theorem sorted {P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop} (s1 : ∀ i j k m, P i j k m → P j i k m) (s2 : ∀ i j k m, P i j k m → P i k j m) (s3 : ∀ i j k m, P i j k m → P i j m k)
    (h : ∀ i j k m, i ≤ j → j ≤ k → k ≤ m → P i j k m) (i j k m : Fin 4) : P i j k m := by
  have n5 : ∀ i j k m, i ≤ j → k ≤ m → i ≤ k → j ≤ m → P i j k m := fun i j k m a b c d => by
    rcases le_total j k with e | e
    · exact h i j k m a e b
    · exact s2 _ _ _ _ (h i k j m c e d)
  have n4 : ∀ i j k m, i ≤ j → k ≤ m → i ≤ k → P i j k m := fun i j k m a b c => by
    rcases le_total j m with e | e
    · exact n5 i j k m a b c e
    · exact s2 _ _ _ _ (s3 _ _ _ _ (s2 _ _ _ _ (n5 i m k j (c.trans b) (b.trans e) c e)))
  have n3 : ∀ i j k m, i ≤ j → k ≤ m → P i j k m := fun i j k m a b => by
    rcases le_total i k with e | e
    · exact n4 i j k m a b e
    · have q := n4 k m i j b a e
      exact s2 _ _ _ _ (s1 _ _ _ _ (s3 _ _ _ _ (s2 _ _ _ _ q)))
  have n2 : ∀ i j k m, i ≤ j → P i j k m := fun i j k m a => by
    rcases le_total k m with e | e
    · exact n3 i j k m a e
    · exact s3 _ _ _ _ (n3 i j m k a e)
  rcases le_total i j with e | e
  · exact n2 i j k m e
  · exact s1 _ _ _ _ (n2 j i k m e)

theorem entry_all {C : List (Fin 4 → ℤ × ℤ)} {N : Fin 4 → Fin 4 → ℤ × ℤ} (hN : ∀ i j, N i j = N j i) (h : ∀ i j k m, i ≤ j → j ≤ k → k ≤ m → Entry C N i j k m) :
    ∀ i j k m, Entry C N i j k m := by
  refine sorted ?_ ?_ ?_ h
  · intro i j k m e
    have q : quads C j i k m = quads C i j k m := by simp only [quads, fun c : Fin 4 → ℤ × ℤ => gm_comm (c j) (c i)]
    unfold Entry at e ⊢
    rw [q, e, hN j i, gm_comm (N j k) (N i m), gm_comm (N j m) (N i k)]; abel
  · intro i j k m e
    have q : quads C i k j m = quads C i j k m := by simp only [quads, fun c : Fin 4 → ℤ × ℤ => gm_swap (c i) (c k) (c j) (c m)]
    unfold Entry at e ⊢
    rw [q, e, hN k j]; abel
  · intro i j k m e
    have q : quads C i j m k = quads C i j k m := by simp only [quads, fun c : Fin 4 → ℤ × ℤ => gm_comm (c m) (c k)]
    unfold Entry at e ⊢
    rw [q, e, hN m k]; abel

/-- **The table of the outer shell.** -/
theorem table_out : ∀ i j k m, Entry foursOut pairsOut i j k m := entry_all (by decide) sorted_out
/-- **The table of the inner shell.** -/
theorem table_in : ∀ i j k m, Entry foursIn pairsIn i j k m := entry_all (by decide) sorted_in

/-! ## Reading a root along a direction of the shadow -/

/-- The four numbers that say what the direction is. -/
def dial (y : Fin 8 → ℝ) (i : Fin 4) : ℝ := (aR *ᵥ y) (Fin.castLE (by norm_num) i)

/-- **A root is read along `y` by its four golden coordinates.** -/
theorem reads {y : Fin 8 → ℝ} (hy : gR *ᵥ y = l • y) (v : V) : Bf (vR v) y = ∑ i, ev l (four v i) * dial y i := by
  have h : ∀ x : V, Bf (vR (goldE8 *ᵥ x)) y = l * Bf (vR x) y := fun x => by
    rw [← gR_vR_vendored, Bf_gR_left_vendored, hy]
    simp [Bf, Matrix.mulVec_smul, dotProduct_smul]
  have e0 : goldE8 *ᵥ ![1, 0, 0, 0, 0, 0, 0, 0] = ![0, 0, 0, 0, 0, -1, 0, 0] := by decide +kernel
  have e1 : goldE8 *ᵥ ![0, 1, 0, 0, 0, 0, 0, 0] = ![0, -1, 0, 0, -1, -1, -1, -1] := by decide +kernel
  have e2 : goldE8 *ᵥ ![0, 0, 1, 0, 0, 0, 0, 0] = ![0, 0, 0, 0, 0, 0, -1, 0] := by decide +kernel
  have e3 : goldE8 *ᵥ ![0, 0, 0, 1, 0, 0, 0, 0] = ![0, 1, 0, 0, 1, 1, 1, 0] := by decide +kernel
  have h0 := h ![1, 0, 0, 0, 0, 0, 0, 0]
  have h1 := h ![0, 1, 0, 0, 0, 0, 0, 0]
  have h2 := h ![0, 0, 1, 0, 0, 0, 0, 0]
  have h3 := h ![0, 0, 0, 1, 0, 0, 0, 0]
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have d0 : dial y 0 = (aR *ᵥ y) 0 := rfl
  have d1 : dial y 1 = (aR *ᵥ y) 1 := rfl
  have d2 : dial y 2 = (aR *ᵥ y) 2 := rfl
  have d3 : dial y 3 = (aR *ᵥ y) 3 := rfl
  rw [Fin.sum_univ_four, d0, d1, d2, d3]
  simp only [Bf] at h0 h1 h2 h3 ⊢
  generalize aR *ᵥ y = w at h0 h1 h2 h3 ⊢
  simp [dotProduct, Fin.sum_univ_eight, vR] at h0 h1 h2 h3
  simp [dotProduct, Fin.sum_univ_eight, vR, four, ev]
  linear_combination ((v 4 : ℝ) - v 5) * h0 - (v 7 : ℝ) * h1 + ((v 4 : ℝ) - v 6) * h2 + ((v 4 : ℝ) - v 7) * h3

/-- Four sums of a product of two doubles. -/
theorem pair_up (q r : Fin 4 → Fin 4 → ℝ) : ∑ i, ∑ j, ∑ k, ∑ m, q i j * r k m = (∑ i, ∑ j, q i j) * ∑ i, ∑ j, r i j := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem square_up (a : Fin 4 → ℝ) : (∑ i, a i) ^ 2 = ∑ i, ∑ j, a i * a j := by rw [sq, Finset.sum_mul_sum]

theorem four_sum (a : Fin 4 → ℝ) : (∑ i, a i) ^ 4 = ∑ i, ∑ j, ∑ k, ∑ m, a i * a j * (a k * a m) := by
  rw [pair_up (fun i j => a i * a j) fun i j => a i * a j, ← square_up]; ring

theorem sum_four (hl : l * l = 1 - l) (T : Fin 4 → ℝ) (C : List (Fin 4 → ℤ × ℤ)) :
    (C.map fun c => (∑ i, ev l (c i) * T i) ^ 4).sum = ∑ i, ∑ j, ∑ k, ∑ m, ev l (quads C i j k m) * (T i * T j * (T k * T m)) := by
  induction C with
  | nil => simp [quads, ev_zero]
  | cons v C ih =>
    have q : ∀ i j k m, ev l (quads (v :: C) i j k m) = ev l (v i) * ev l (v j) * (ev l (v k) * ev l (v m)) + ev l (quads C i j k m) := fun i j k m => by
      simp only [quads, List.map_cons, List.sum_cons, ev_add, ev_gm hl]
    rw [List.map_cons, List.sum_cons, ih, four_sum]
    simp only [q, add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring

theorem sum_two (hl : l * l = 1 - l) (T : Fin 4 → ℝ) (C : List (Fin 4 → ℤ × ℤ)) :
    (C.map fun c => (∑ i, ev l (c i) * T i) ^ 2).sum = ∑ i, ∑ j, ev l (pairs C i j) * (T i * T j) := by
  induction C with
  | nil => simp [pairs, ev_zero]
  | cons v C ih =>
    have q : ∀ i j, ev l (pairs (v :: C) i j) = ev l (v i) * ev l (v j) + ev l (pairs C i j) := fun i j => by
      simp only [pairs, List.map_cons, List.sum_cons, ev_add, ev_gm hl]
    rw [List.map_cons, List.sum_cons, ih, square_up]
    simp only [q, add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem three_ways (q : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ m, (q i j * q k m + q i k * q j m + q i m * q j k) = 3 * (∑ i, ∑ j, q i j) ^ 2 := by
  have a := pair_up q q
  have b : ∑ i, ∑ j, ∑ k, ∑ m, q i k * q j m = ∑ i, ∑ j, ∑ k, ∑ m, q i j * q k m :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have c : ∑ i, ∑ j, ∑ k, ∑ m, q i m * q j k = ∑ i, ∑ j, ∑ k, ∑ m, q i j * q k m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k m => q i m * q j k)]
    exact Finset.sum_comm
  simp only [Finset.sum_add_distrib]
  rw [b, c, a]; ring

theorem law_of_table (hl : l * l = 1 - l) {C : List (Fin 4 → ℤ × ℤ)} {N : Fin 4 → Fin 4 → ℤ × ℤ} (hN : ∀ i j, pairs C i j = N i j) (hT : ∀ i j k m, Entry C N i j k m) (T : Fin 4 → ℝ) :
    60 * (C.map fun c => (∑ i, ev l (c i) * T i) ^ 4).sum = (C.map fun c => (∑ i, ev l (c i) * T i) ^ 2).sum ^ 2 := by
  have e : ∀ i j k m, 180 * ev l (quads C i j k m) = ev l (N i j) * ev l (N k m) + ev l (N i k) * ev l (N j m) + ev l (N i m) * ev l (N j k) := fun i j k m => by
    have h := congrArg (ev l) (hT i j k m)
    rw [ev_add, ev_add, ev_gm hl, ev_gm hl, ev_gm hl] at h
    rw [← h]; simp [ev]; ring
  have a : 180 * ∑ i, ∑ j, ∑ k, ∑ m, ev l (quads C i j k m) * (T i * T j * (T k * T m)) = 3 * (∑ i, ∑ j, ev l (N i j) * (T i * T j)) ^ 2 := by
    rw [← three_ways fun i j => ev l (N i j) * (T i * T j)]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by
      linear_combination (T i * T j * (T k * T m)) * e i j k m
  rw [sum_four hl, sum_two hl]
  simp only [hN]
  linear_combination a / 3

/-- The second powers, on all eight coordinates. -/
theorem sum_eight (w : Fin 8 → ℝ) (L : List V) : (L.map fun v => (vR v ⬝ᵥ w) ^ 2).sum = ∑ i, ∑ j, (two L i j : ℝ) * (w i * w j) := by
  induction L with
  | nil => simp [two]
  | cons v L ih =>
    have q : ∀ i j, (two (v :: L) i j : ℝ) = (v i : ℝ) * v j + two L i j := fun i j => by simp [two]
    have z : (vR v ⬝ᵥ w) ^ 2 = ∑ i, ∑ j, (vR v i * w i) * (vR v j * w j) := by rw [sq, dotProduct, Finset.sum_mul_sum]
    simp only [List.map_cons, List.sum_cons, ih, z, q, add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [vR]; ring

theorem second_of_table {y : Fin 8 → ℝ} (hy : gR *ᵥ y = l • y) {L : List V} {M : Matrix (Fin 8) (Fin 8) ℤ} {a b : ℤ} (hM : ∀ i j, two L i j = M i j)
    (hA : M * cartanE8 = a • 1 + b • goldE8) : (L.map fun v => Bf (vR v) y ^ 2).sum = (a + b * l) * Bf y y := by
  have hs : ∀ v w : Fin 8 → ℝ, Bf v w = v ⬝ᵥ (aR *ᵥ w) := fun _ _ => rfl
  simp only [hs, sum_eight, hM]
  have hR : (Int.castRingHom ℝ).mapMatrix M * aR = (a : ℝ) • 1 + (b : ℝ) • gR := by
    rw [aR, ← map_mul, hA, gR]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Int.coe_castRingHom]
    split_ifs <;> push_cast <;> ring
  have e : ∑ i, ∑ j, (M i j : ℝ) * ((aR *ᵥ y) i * (aR *ᵥ y) j) = (aR *ᵥ y) ⬝ᵥ ((Int.castRingHom ℝ).mapMatrix M *ᵥ (aR *ᵥ y)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring_nf
  rw [e, Matrix.mulVec_mulVec, hR, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hy, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_comm]
  simp only [smul_eq_mul]; ring_nf

/-! ## The shadow -/

variable {t : ℝ}

/-- The golden operator multiplies the shadow by `(t − 1)/2`. -/
theorem shadow (ht : t * t = 5) (x : Fin 8 → ℝ) : gR *ᵥ proj t x = ((t - 1) / 2) • proj t x := by
  rw [proj_apply_vendored, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, gR_gR_mulVec_vendored]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (-(x i) / 20 - (gR *ᵥ x) i / 10) * ht

theorem gold (ht : t * t = 5) : (t - 1) / 2 * ((t - 1) / 2) = 1 - (t - 1) / 2 := by linear_combination ht / 4

theorem drop (ht : t * t = 5) (v : V) (x : Fin 8 → ℝ) : Bf (proj t (vR v)) (proj t x) = Bf (vR v) (proj t x) := by
  rw [Bf_proj_left_vendored]
  congr 1
  have h := proj_idem_vendored t ht
  exact congrArg (fun f : Module.End ℝ (Fin 8 → ℝ) => f x) h

/-- **The square law**: the fourth powers are read from the second. -/
theorem square_law (ht : t * t = 5) (x : Fin 8 → ℝ) {s : ℤ} (hs : s = 0 ∨ s = -2) :
    60 * ((shell s).map fun v => Bf (proj t (vR v)) (proj t x) ^ 4).sum = ((shell s).map fun v => Bf (proj t (vR v)) (proj t x) ^ 2).sum ^ 2 := by
  simp only [drop ht, reads (shadow ht x)]
  rcases hs with rfl | rfl
  · have h := law_of_table (gold ht) pairs_out table_out (dial (proj t x))
    rw [← shell_fours_out, List.map_map, List.map_map] at h; exact h
  · have h := law_of_table (gold ht) pairs_in table_in (dial (proj t x))
    rw [← shell_fours_in, List.map_map, List.map_map] at h; exact h

/-- **The second powers of one shell**: `30 r² |u|²`, with `r² = 1 + t/5` for the outer shell and `1 − t/5` for the inner. -/
theorem second (ht : t * t = 5) (x : Fin 8 → ℝ) :
    ((shell 0).map fun v => Bf (proj t (vR v)) (proj t x) ^ 2).sum = 30 * (1 + t / 5) * Bf (proj t x) (proj t x) ∧
      ((shell (-2)).map fun v => Bf (proj t (vR v)) (proj t x) ^ 2).sum = 30 * (1 - t / 5) * Bf (proj t x) (proj t x) := by
  simp only [drop ht]
  constructor
  · rw [second_of_table (shadow ht x) two_out (a := 36) (b := 12) twoOut_cartan]; push_cast; ring
  · rw [second_of_table (shadow ht x) two_in (a := 24) (b := -12) twoIn_cartan]; push_cast; ring

/-- **The fourth powers of one shell**: `15 r⁴ |u|⁴`. -/
theorem fourth (ht : t * t = 5) (x : Fin 8 → ℝ) :
    ((shell 0).map fun v => Bf (proj t (vR v)) (proj t x) ^ 4).sum = 15 * (1 + t / 5) ^ 2 * Bf (proj t x) (proj t x) ^ 2 ∧
      ((shell (-2)).map fun v => Bf (proj t (vR v)) (proj t x) ^ 4).sum = 15 * (1 - t / 5) ^ 2 * Bf (proj t x) (proj t x) ^ 2 := by
  have a := square_law ht x (s := 0) (Or.inl rfl)
  have b := square_law ht x (s := -2) (Or.inr rfl)
  rw [(second ht x).1] at a
  rw [(second ht x).2] at b
  exact ⟨by linear_combination a / 60, by linear_combination b / 60⟩

/-- Each shell has 120 points, of the squared radius `1 + t/5` or `1 − t/5`. -/
theorem shell_size (ht : t * t = 5) : (shell 0).length = 120 ∧ (shell (-2)).length = 120 ∧
    (∀ v ∈ shell 0, Bf (proj t (vR v)) (proj t (vR v)) = 1 + t / 5) ∧ ∀ v ∈ shell (-2), Bf (proj t (vR v)) (proj t (vR v)) = 1 - t / 5 := by
  have r : ∀ v : V, ip v v = 2 → Bf (proj t (vR v)) (proj t (vR v)) = 1 + (1 + (ip v (goldE8 *ᵥ v) : ℝ)) / 5 * t := fun v hv => by
    rw [Bf_proj_self_vendored t ht, gR_vR_vendored, Bf_vR_vendored, Bf_vR_vendored, hv]; push_cast; ring
  refine ⟨?_, ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [shell, ← List.countP_eq_length_filter]; exact roots_G_count_zero_vendored
  · rw [shell, ← List.countP_eq_length_filter]; exact roots_G_count_neg_two_vendored
  · have h := List.mem_filter.1 hv
    rw [r v (roots_norm_two_vendored v h.1), of_decide_eq_true h.2]; push_cast; ring
  · have h := List.mem_filter.1 hv
    rw [r v (roots_norm_two_vendored v h.1), of_decide_eq_true h.2]; push_cast; ring

/-- **One shell shows no direction**, to the second and the fourth power. -/
theorem no_direction (ht : t * t = 5) {x y : Fin 8 → ℝ} (h : Bf (proj t x) (proj t x) = Bf (proj t y) (proj t y)) {s : ℤ} (hs : s = 0 ∨ s = -2) :
    ((shell s).map fun v => Bf (proj t (vR v)) (proj t x) ^ 2).sum = ((shell s).map fun v => Bf (proj t (vR v)) (proj t y) ^ 2).sum ∧
      ((shell s).map fun v => Bf (proj t (vR v)) (proj t x) ^ 4).sum = ((shell s).map fun v => Bf (proj t (vR v)) (proj t y) ^ 4).sum := by
  rcases hs with rfl | rfl
  · rw [(second ht x).1, (second ht y).1, (fourth ht x).1, (fourth ht y).1, h]; exact ⟨rfl, rfl⟩
  · rw [(second ht x).2, (second ht y).2, (fourth ht x).2, (fourth ht y).2, h]; exact ⟨rfl, rfl⟩

end RH.NightSpace.OneShell

#print axioms RH.NightSpace.OneShell.table_out
#print axioms RH.NightSpace.OneShell.table_in
#print axioms RH.NightSpace.OneShell.reads
#print axioms RH.NightSpace.OneShell.shadow
#print axioms RH.NightSpace.OneShell.square_law
#print axioms RH.NightSpace.OneShell.second
#print axioms RH.NightSpace.OneShell.fourth
#print axioms RH.NightSpace.OneShell.shell_size
#print axioms RH.NightSpace.OneShell.no_direction
