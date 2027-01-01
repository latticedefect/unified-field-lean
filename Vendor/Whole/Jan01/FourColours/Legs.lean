import Vendor.Whole.Jan01.FourColours.Frame
import Vendor.Whole.Dec27.ColourTime.ColourTime

/-!
# The three colours of the star are the quark colours and the families turned together, and the sign is the hand

**In plain words.** The tree has two things called colour in `E₈`. `RH.ColourTime.eight` (Tom: "8d should be 6 each color + and _ and time + and -") has eight roots at right angles: three colours and time, each with a sign; triality turns the three colours and leaves time alone. `RH.ColourGlue` and `Frame.lean` have the colour `SU(3)`, whose three
colours lie at 120° in a plane. Are they the same?

**Not by themselves.** `same_word_ip`: two roots with the same word are at right angles exactly when they differ in two of the four places, family, colour, left, right. Two quarks that differ only in colour are at 60° (`colour_alone_sixty`), and the star's colours are at 90°. **`not_colour_alone`**: no map of `E₈` into itself that keeps products
makes triality the turn of the three quark colours alone.

**Together with the families, yes, exactly.**
* `hand`: an isometry of `E₈` onto itself (`hand_lat`, `hand_ip`, `hand_back`, `back_hand`).
* **`hand_colours`**: it takes the colour `c` of sign `+` to the left-handed up quark of the colour `c` in the family `c`, and the colour `c` of sign `−` to the anti-up quark of that colour and family. `hand_up`: these are `gen16`'s, with the charges `2/3` and `−2/3`.
* **`hand_time`**: it takes time of sign `+` to a root of the left `SU(3)`, time of sign `−` to a root of the right `SU(3)`, both without electric charge, and the centre of each star to a charged root of the same hand.
* **`hand_tri`**: through it triality is the turn `1 → 2 → 3` of the three families and of the three quark colours at once, and nothing else moves. **`tri_keeps_charge`**: so triality keeps the electric charge, and the digits of every vector.
* **`sign_is_hand`**: what lies in the star of sign `+` has nothing on the right, and what lies in the star of sign `−` nothing on the left. `locked`: in the star `+` the family places and the colour places hold the same three numbers; in the star `−` opposite ones.

**What it teaches.** The eight of `ColourTime` are one up quark of each colour, all in different families, their antiquarks, and one neutral weak root for each hand. The sign of the eight is the hand. "Colour" there is colour and family locked together; the `SU(3)` of the strong force is the half of that turn that leaves the families alone.

**Triviality check.** That triality fixes two hexagonal planes of an `A₂⁴` and turns two is `RH.RootTriangle.triality_on_planes`, and `RootTriangle.triC` carries it onto the tetracode's planes, with the first two fixed. New here: which two can be the turned ones without breaking the table of matter (family and colour), what the signs and the legs then are, and
that colour alone is impossible.

**What is not here.** `hand` is a choice: another isometry puts other roots in the places of the eight, for instance with left and right as the turned pair (`RootTriangle.triC` through `mat`). That time is a weak root is where this choice puts it, not a statement about time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourColours

open Finset RH.GluedGenus RH.ColourGlue RH.ThesisCh8 RH.ColourTime RH.LisiTriality
open RH.FamilyCoupling (V8 ip ip_expand Lat root_iff lat_add root_of)

/-! ## 1. Two states of one word -/

/-- The product of two vectors, from their parts on the four `A₂`. -/
theorem ip_pairing {x y : V8} (hx : Lat x) (hy : Lat y) : 3 * ip x y = 4 * ∑ i, (2 * ((pairing x i).1 * (pairing y i).1) + (pairing x i).1 * (pairing y i).2 + (pairing x i).2 * (pairing y i).1 + 2 * ((pairing x i).2 * (pairing y i).2)) := by
  have h : ∑ i, (2 * ((∑ k, x k * colourRoot i 0 k) * (∑ k, y k * colourRoot i 0 k)) + (∑ k, x k * colourRoot i 0 k) * (∑ k, y k * colourRoot i 1 k) +
      (∑ k, x k * colourRoot i 1 k) * (∑ k, y k * colourRoot i 0 k) + 2 * ((∑ k, x k * colourRoot i 1 k) * (∑ k, y k * colourRoot i 1 k))) = 12 * ip x y := by
    simp only [ip_expand, Fin.sum_univ_four, Fin.sum_univ_eight]
    simp [colourRoot]; ring
  have h2 : ∑ i, (2 * ((∑ k, x k * colourRoot i 0 k) * (∑ k, y k * colourRoot i 0 k)) + (∑ k, x k * colourRoot i 0 k) * (∑ k, y k * colourRoot i 1 k) +
      (∑ k, x k * colourRoot i 1 k) * (∑ k, y k * colourRoot i 0 k) + 2 * ((∑ k, x k * colourRoot i 1 k) * (∑ k, y k * colourRoot i 1 k))) =
      16 * ∑ i, (2 * ((pairing x i).1 * (pairing y i).1) + (pairing x i).1 * (pairing y i).2 + (pairing x i).2 * (pairing y i).1 + 2 * ((pairing x i).2 * (pairing y i).2)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [(pairing_spec hx i).1, (pairing_spec hx i).2, (pairing_spec hy i).1, (pairing_spec hy i).2]; ring
  linarith

/-- The state of `y` on the `i`-th place: its pairings with the two simple roots there. -/
def state (y : V8) (i : Fin 4) : ℤ × ℤ := pairing (mat.symm y) i

/-- **Two states of one word**: `ip/4` is two less the number of places where they differ. So they are at right angles exactly when they differ in two places. -/
theorem same_word_ip {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) {x y : V8} (hx : x ∈ withWord w) (hy : y ∈ withWord w) :
    ip x y = 4 * (2 - ((univ.filter fun i => state x i ≠ state y i).card : ℤ)) := by
  have back : ∀ {z : V8}, z ∈ withWord w → mat.symm z ∈ rootsOf w := fun {z} hz => by
    obtain ⟨h1, h3⟩ := mem_filter.1 hz
    obtain ⟨h1, h2⟩ := (root_iff z).1 h1
    refine mem_rootsOf.2 ⟨⟨mat_symm_lat h1, ?_⟩, h3⟩
    rw [← mat.apply_symm_apply z, mat_ip] at h2
    rw [← h2]; exact sum_congr rfl fun i _ => pow_two _
  have bx := back hx; have bY := back hy
  have sx := fun i => Fintype.mem_piFinset.1 (mem_coe.1 ((roots_states hw h0).mapsTo (mem_coe.2 bx))) i
  have sy := fun i => Fintype.mem_piFinset.1 (mem_coe.1 ((roots_states hw h0).mapsTo (mem_coe.2 bY))) i
  have one : ∀ a : ZMod 3, ∀ p ∈ states a, ∀ q ∈ states a, 2 * (p.1 * q.1) + p.1 * q.2 + p.2 * q.1 + 2 * (p.2 * q.2) = 2 * (if a = 0 then 0 else 1) - 3 * (if p ≠ q then 1 else 0) := by decide
  have e := ip_pairing (mem_rootsOf.1 bx).1.1 (mem_rootsOf.1 bY).1.1
  rw [sum_congr rfl fun i _ => one (w i) _ (sx i) _ (sy i), sum_sub_distrib, ← mul_sum, ← mul_sum, sum_occupied hw h0] at e
  have c : ((univ.filter fun i => state x i ≠ state y i).card : ℤ) = ∑ i, if pairing (mat.symm x) i ≠ pairing (mat.symm y) i then (1 : ℤ) else 0 := by
    rw [card_filter]; push_cast; rfl
  have k : ip x y = ip (mat.symm x) (mat.symm y) := by
    have := mat_ip (mat.symm x) (mat.symm y)
    rwa [mat.apply_symm_apply, mat.apply_symm_apply] at this
  rw [k, c]; linarith

/-- **Two quarks that differ only in colour are at 60°**, not at right angles. -/
theorem colour_alone_sixty {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) {x y : V8} (hx : x ∈ withWord w) (hy : y ∈ withWord w)
    (h1 : state x 1 ≠ state y 1) (h : ∀ i, i ≠ 1 → state x i = state y i) : ip x y = 4 := by
  have : (univ.filter fun i => state x i ≠ state y i) = {1} := by
    ext i; by_cases e : i = 1
    · subst e; simp [h1]
    · simp [e, h i e]
  rw [same_word_ip hw h0 hx hy, this]; simp

/-- The turn of the three quark colours alone: `RH.ThesisCh8.sig` on all eight places. -/
def colourTurn (y : V8) : V8 := ![y 0, y 1, y 2, y 3, y 4, y 7, y 5, y 6]

theorem colourTurn_lift (s : Fin 3 → ℤ) (y : Fin 5 → ℤ) : colourTurn (lift s y) = lift s (sig y) := by
  funext i; fin_cases i <;> rfl

/-- No root is turned through a right angle by the turn of the colours alone. -/
theorem colourTurn_never_right {y : V8} (hy : Lat y) (n : ip y y = 8) : ip y (colourTurn y) ≠ 0 := by
  intro h
  rw [ip_expand] at n h
  simp only [colourTurn, Matrix.cons_val] at h
  have p6 := hy.1 6; have p5 := hy.1 5; have p7 := hy.1 7
  obtain ⟨u, hu⟩ : ∃ u, y 5 = y 6 + 2 * u := ⟨(y 5 - y 6) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, y 6 = y 7 + 2 * v := ⟨(y 6 - y 7) / 2, by omega⟩
  have k : u * u + u * v + v * v = 2 := by
    rw [hu, hv] at n h
    linarith
  have a : -1 ≤ u ∧ u ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u + 2 * v)]
  have b : -1 ≤ v ∧ v ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * u + v)]
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  interval_cases u <;> interval_cases v <;> omega

/-- **Triality is not the turn of the quark colours alone**, in any coordinates: no map of `E₈` into itself that keeps products carries one to the other. -/
theorem not_colour_alone : ¬ ∃ S : V8 → V8, (∀ x, Lat x → Lat (S x)) ∧ (∀ x y, Lat x → Lat y → ip (S x) (S y) = ip x y) ∧ ∀ x, Lat x → S (tri x) = colourTurn (S x) := by
  rintro ⟨S, h1, h2, h3⟩
  have l : ∀ c, Lat (colour 0 c) := fun c => colour_inE8 0 c
  refine colourTurn_never_right (h1 _ (l 0)) (by rw [h2 _ _ (l 0) (l 0)]; decide) ?_
  rw [← h3 _ (l 0), tri_colour, h2 _ _ (l 0) (l _)]; decide

/-! ## 2. The isometry -/

/-- Twice the image of a vector. -/
def handNum (y : V8) : V8 := ![-y 0 - y 1 - y 4 - y 5, -y 2 - y 3 + y 6 + y 7, -y 0 + y 1 + y 4 - y 5, y 2 - y 3 - y 6 + y 7, y 2 - y 3 + y 6 - y 7, -y 0 - y 1 + y 4 + y 5,
  -y 2 - y 3 - y 6 - y 7, -y 0 + y 1 - y 4 + y 5]

/-- **From the star's coordinates to the generation's.** -/
def hand (y : V8) : V8 := fun i => handNum y i / 2

/-- Twice the image on the way back. -/
def backNum (y : V8) : V8 := ![-y 0 - y 2 - y 5 - y 7, -y 0 + y 2 - y 5 + y 7, -y 1 + y 3 + y 4 - y 6, -y 1 - y 3 - y 4 - y 6, -y 0 + y 2 + y 5 - y 7, -y 0 - y 2 + y 5 + y 7,
  y 1 - y 3 + y 4 - y 6, y 1 + y 3 - y 4 - y 6]

/-- The way back. -/
def back (y : V8) : V8 := fun i => backNum y i / 2

theorem coords {x : V8} (hx : Lat x) : x 1 % 2 = x 0 % 2 ∧ x 2 % 2 = x 0 % 2 ∧ x 3 % 2 = x 0 % 2 ∧ x 4 % 2 = x 0 % 2 ∧ x 5 % 2 = x 0 % 2 ∧ x 6 % 2 = x 0 % 2 ∧ x 7 % 2 = x 0 % 2 ∧
    (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7) % 4 = 0 :=
  ⟨hx.1 1, hx.1 2, hx.1 3, hx.1 4, hx.1 5, hx.1 6, hx.1 7, by rw [← Fin.sum_univ_eight]; exact hx.2⟩

theorem two_hand {x : V8} (hx : Lat x) (i : Fin 8) : 2 * hand x i = handNum x i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hs⟩ := coords hx
  fin_cases i <;> simp [hand, handNum] <;> omega

theorem two_back {y : V8} (hy : Lat y) (i : Fin 8) : 2 * back y i = backNum y i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hs⟩ := coords hy
  fin_cases i <;> simp [back, backNum] <;> omega

/-- The form of a lattice vector: one number, six even gaps, and an even sum of half the gaps. -/
theorem lat_form {x : V8} (hx : Lat x) : ∃ c a1 a2 a3 a4 a5 a6 s : ℤ,
    x = ![c, c + 2 * a1, c + 2 * a2, c + 2 * a3, c + 2 * a4, c + 2 * a5, c + 2 * a6, c + 2 * (2 * s - a1 - a2 - a3 - a4 - a5 - a6)] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hs⟩ := coords hx
  have g : ∀ {a b : ℤ}, a % 2 = b % 2 → ∃ k, a = b + 2 * k := fun {a b} h => ⟨(a - b) / 2, by omega⟩
  obtain ⟨a1, e1⟩ := g h1; obtain ⟨a2, e2⟩ := g h2; obtain ⟨a3, e3⟩ := g h3; obtain ⟨a4, e4⟩ := g h4
  obtain ⟨a5, e5⟩ := g h5; obtain ⟨a6, e6⟩ := g h6; obtain ⟨a7, e7⟩ := g h7
  obtain ⟨s, es⟩ : ∃ s, 2 * s = a1 + a2 + a3 + a4 + a5 + a6 + a7 := ⟨(a1 + a2 + a3 + a4 + a5 + a6 + a7) / 2, by omega⟩
  refine ⟨x 0, a1, a2, a3, a4, a5, a6, s, ?_⟩
  funext i
  fin_cases i <;> simp <;> omega

/-- It takes `E₈` into `E₈`. -/
theorem hand_lat {x : V8} (hx : Lat x) : Lat (hand x) := by
  have e := two_hand hx
  obtain ⟨c, a1, a2, a3, a4, a5, a6, s, rfl⟩ := lat_form hx
  have v : hand ![c, c + 2 * a1, c + 2 * a2, c + 2 * a3, c + 2 * a4, c + 2 * a5, c + 2 * a6, c + 2 * (2 * s - a1 - a2 - a3 - a4 - a5 - a6)] =
      ![-2 * c - a1 - a4 - a5, 2 * s - a1 - 2 * a2 - 2 * a3 - a4 - a5, a1 + a4 - a5 - c + c, 2 * s - a1 - 2 * a3 - a4 - a5 - 2 * a6, -2 * s + a1 + 2 * a2 + a4 + a5 + 2 * a6,
        -a1 + a4 + a5, -2 * c - 2 * s + a1 + a4 + a5, a1 - a4 + a5] := by
    funext i
    have := e i
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) (this.trans ?_)
    fin_cases i <;> simp [handNum] <;> ring
  rw [v]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_eight]; omega

/-- **It keeps every product.** -/
theorem hand_ip {x z : V8} (hx : Lat x) (hz : Lat z) : ip (hand x) (hand z) = ip x z := by
  have k : 4 * ip (hand x) (hand z) = ∑ i, handNum x i * handNum z i := by
    rw [ip, mul_sum]; exact sum_congr rfl fun i _ => by rw [← two_hand hx, ← two_hand hz]; ring
  have : 4 * ip (hand x) (hand z) = 4 * ip x z := by
    rw [k, ip_expand, Fin.sum_univ_eight]; simp only [handNum, Matrix.cons_val]; ring
  omega

theorem back_lat {y : V8} (hy : Lat y) : Lat (back y) := by
  have e := two_back hy
  obtain ⟨c, a1, a2, a3, a4, a5, a6, s, rfl⟩ := lat_form hy
  have v : back ![c, c + 2 * a1, c + 2 * a2, c + 2 * a3, c + 2 * a4, c + 2 * a5, c + 2 * a6, c + 2 * (2 * s - a1 - a2 - a3 - a4 - a5 - a6)] =
      ![-2 * c - 2 * s + a1 + a3 + a4 + a6, 2 * s - a1 - a3 - a4 - 2 * a5 - a6, -a1 + a3 + a4 - a6, -2 * c - a1 - a3 - a4 - a6, -2 * s + a1 + 2 * a2 + a3 + a4 + 2 * a5 + a6,
        2 * s - a1 - 2 * a2 - a3 - a4 - a6, a1 - a3 + a4 - a6, a1 + a3 - a4 - a6] := by
    funext i
    have := e i
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) (this.trans ?_)
    fin_cases i <;> simp [backNum] <;> ring
  rw [v]
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_eight]; omega

theorem back_hand {x : V8} (hx : Lat x) : back (hand x) = x := by
  have e := two_hand hx
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp only [handNum, Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7
  funext i
  fin_cases i <;> simp only [back, backNum, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega

theorem hand_back {y : V8} (hy : Lat y) : hand (back y) = y := by
  have e := two_back hy
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp only [backNum, Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7
  funext i
  fin_cases i <;> simp only [hand, handNum, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega

/-! ## 3. Where the eight go -/

/-- Three numbers, `1` at the place `c` and `−1` at the other two: the weight of the family `c`, and the quark colour `c`. -/
def one (c : Fin 3) : Fin 3 → ℤ := fun i => if i = c then 1 else -1

/-- The left-handed up quark of the colour `c`, and the anti-up quark of the colour `c`, in the last five places. -/
def upL (c : Fin 3) : Fin 5 → ℤ := ![1, 1, one c 0, one c 1, one c 2]
def upR (c : Fin 3) : Fin 5 → ℤ := ![-1, 1, -one c 0, -one c 1, -one c 2]

/-- **The colours of the star are up quarks**: sign `+`, the colour `c` in the family `c`, left-handed; sign `−`, its antiquark. -/
theorem hand_colours (c : Fin 3) : hand (colour 0 c) = lift (one c) (upL c) ∧ hand (colour 1 c) = lift (one c) (upR c) := by
  revert c; decide

/-- They are in the generation of `gen16`, a weak doublet of charge `2/3` and a singlet of charge `−2/3`. -/
theorem hand_up (c : Fin 3) : (upL c ∈ gen16 ∧ t3 (upL c) = 2 ∧ charge (hand (colour 0 c)) = 2 / 3) ∧ (upR c ∈ gen16 ∧ t3 (upR c) = 0 ∧ charge (hand (colour 1 c)) = -2 / 3) := by
  have h : (upL c ∈ gen16 ∧ t3 (upL c) = 2 ∧ hyp (upL c) = 2) ∧ (upR c ∈ gen16 ∧ t3 (upR c) = 0 ∧ hyp (upR c) = -8) := by revert c; decide
  have a := charge_gen (one c) (upL c); have b := charge_gen (one c) (upR c)
  rw [h.1.2.1, h.1.2.2] at a; rw [h.2.2.1, h.2.2.2] at b
  rw [(hand_colours c).1, (hand_colours c).2]
  refine ⟨⟨h.1.1, h.1.2.1, ?_⟩, h.2.1, h.2.2.1, ?_⟩
  · push_cast at a; linarith
  · push_cast at b; linarith

/-- **Time goes to a neutral weak root of each hand**, sign `+` to the left and sign `−` to the right; and the centre of the star to a charged root of that hand. -/
theorem hand_time : hand (time 0) = -(placeRoot 2 0 + placeRoot 2 1) ∧ hand (time 1) = -(placeRoot 3 0 + placeRoot 3 1) ∧ charge (hand (time 0)) = 0 ∧ charge (hand (time 1)) = 0 ∧
    hand (node 0) = -placeRoot 2 0 ∧ hand (node 1) = -placeRoot 3 0 := by
  obtain ⟨-, -, ⟨e, f⟩, g, h⟩ := placeRoot_eq
  have a : hand (time 0) = ![1, 1, 1, 1, 1, 1, 1, 1] := by decide
  have b : hand (time 1) = ![1, 1, 1, -1, 1, -1, -1, -1] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a, e, f]; decide
  · rw [b, g, h]; decide
  · rw [a, charge_apply]; simp; norm_num
  · rw [b, charge_apply]; simp; norm_num
  · rw [e]; decide
  · rw [g]; decide

/-! ## 4. Triality is the turn of the families and the colours together -/

/-- The turn of the three families and of the three quark colours at once. -/
def bothTurn (y : V8) : V8 := ![y 2, y 0, y 1, y 3, y 4, y 7, y 5, y 6]

/-- **Triality turns the families and the colours together.** -/
theorem hand_tri {x : V8} (hx : Lat x) : hand (tri x) = bothTurn (hand x) := by
  have a := two_hand hx
  have b := two_hand (tri_inE8 hx)
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := two_mul_tri_explicit hx
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4; have a5 := a 5; have a6 := a 6; have a7 := a 7
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5; have b6 := b 6; have b7 := b 7
  simp only [handNum, Matrix.cons_val] at a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
  funext i
  fin_cases i <;> simp only [bothTurn, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> linarith

/-- **So triality keeps the electric charge and the four digits.** -/
theorem tri_keeps_charge {x : V8} (hx : Lat x) : charge (hand (tri x)) = charge (hand x) ∧ ∀ i, digit i (hand (tri x)) = digit i (hand x) := by
  rw [hand_tri hx]
  have e := digit_eq (bothTurn (hand x)); have f := digit_eq (hand x)
  constructor
  · rw [charge_apply, charge_apply]; simp only [bothTurn, Matrix.cons_val]; ring
  · simp only [bothTurn, Matrix.cons_val] at e
    intro i
    fin_cases i
    · exact e.1.trans (Eq.trans (by ring) f.1.symm)
    · exact e.2.1.trans (Eq.trans (by ring) f.2.1.symm)
    · exact e.2.2.1.trans (Eq.trans (by ring) f.2.2.1.symm)
    · exact e.2.2.2.trans (Eq.trans (by ring) f.2.2.2.symm)

/-- **In the star of sign `+` the families and the colours hold the same three numbers, in the star of sign `−` opposite ones.** -/
theorem locked {x : V8} (hx : Lat x) :
    ((x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0) → hand x 5 = hand x 0 ∧ hand x 6 = hand x 1 ∧ hand x 7 = hand x 2) ∧
    ((x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0) → hand x 5 = -hand x 0 ∧ hand x 6 = -hand x 1 ∧ hand x 7 = -hand x 2) := by
  have a := two_hand hx
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a5 := a 5; have a6 := a 6; have a7 := a 7
  simp only [handNum, Matrix.cons_val] at a0 a1 a2 a5 a6 a7
  constructor
  · rintro ⟨h4, h5, h6, h7⟩; rw [h4, h5] at a0 a2 a5 a7; rw [h6, h7] at a1 a6; omega
  · rintro ⟨h0, h1, h2, h3⟩; rw [h0, h1] at a0 a2 a5 a7; rw [h2, h3] at a1 a6; omega

/-- **The sign is the hand**: the star of sign `+` has nothing on the right, the star of sign `−` nothing on the left. -/
theorem sign_is_hand {x : V8} (hx : Lat x) :
    ((x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0) → digit 3 (hand x) = 0 ∧ ∀ a, ip (hand x) (placeRoot 3 a) = 0) ∧
    ((x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0) → digit 2 (hand x) = 0 ∧ ∀ a, ip (hand x) (placeRoot 2 a) = 0) := by
  obtain ⟨-, -, ⟨e, f⟩, g, h⟩ := placeRoot_eq
  have t : (3 : ZMod 3) = 0 := by decide
  have a3 := two_hand hx 3; have a4 := two_hand hx 4
  simp only [handNum, Matrix.cons_val] at a3 a4
  obtain ⟨-, -, d2, d3⟩ := digit_eq (hand x)
  constructor
  · intro k
    obtain ⟨l5, l6, l7⟩ := (locked hx).1 k
    have l : hand x 4 = hand x 3 := by rw [k.2.2.1, k.2.2.2] at a3 a4; omega
    refine ⟨by rw [d3, l5, l6, l7]; linear_combination ((hand x 0 : ZMod 3) + hand x 1 + hand x 2) * t, fun a => ?_⟩
    fin_cases a
    · show ip (hand x) (placeRoot 3 0) = 0; rw [g, ip_expand, l5, l6, l7, l]; simp; ring
    · show ip (hand x) (placeRoot 3 1) = 0; rw [h, ip_expand, l]; simp
  · intro k
    obtain ⟨l5, l6, l7⟩ := (locked hx).2 k
    have l : hand x 4 = -hand x 3 := by rw [k.2.2.1, k.2.2.2] at a3 a4; omega
    refine ⟨by rw [d2, l5, l6, l7]; push_cast; ring, fun a => ?_⟩
    fin_cases a
    · show ip (hand x) (placeRoot 2 0) = 0; rw [e, ip_expand, l5, l6, l7, l]; simp; ring
    · show ip (hand x) (placeRoot 2 1) = 0; rw [f, ip_expand, l]; simp

end RH.FourColours
