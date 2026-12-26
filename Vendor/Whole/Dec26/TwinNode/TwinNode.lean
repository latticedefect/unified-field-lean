import Vendor.Whole.Dec25.AbcStacking.TwistedNode

/-!
# A five-fold node is a twin of the time crystal, and the soccer ball's pentagons are twelve of them

Tom, 2026-12-26: "isn't there some weird thing where you can get a hexagon from just pentagon points", "no all 3", "related", "we say the 111 diagonal is
time axis on the time crystal", "yeah reflection a lot of penrose stuff is related to this", "this is really just about trapping light into mass".

The close-packed crystal seen down `(111)`, its time axis (`ColourStack.lean`): `plane x` is the shadow of a point on the hexagonal layer, `height x` its time, and the
colour of the shadow is minus the time, mod three (`colour_eq_height`). `TwistedNode.lean`: a sixth of a turn of the layer takes each colour to its anticolour.

* **`over_iff_tint`**: over each place `v` of the shadow the crystal has exactly the times `h ≡ −colour v (mod 3)`.
* **`node_reverses`**: going round a node of `k` sectors, the crystal comes back with its time multiplied by `(−1)^k`. **`five_is_twin`**: round a five-fold node it comes
  back as its own time reversal, the stacking `ABC` read as `ACB`: the twin of the crystal. `six_is_crystal`: round six, itself. `not_own_twin`: the twin is another crystal
  over every coloured place.
* **`mirror_is_twin`**: a mirror of the layer, `(p, q) ↦ (q, p)`, does the same. A five-fold node is a reflection of time.
* **The soccer ball.** `ball_faces`, **`twelve_pentagons`**: a ball of pentagons and hexagons with three faces at each corner has exactly twelve pentagons.
  **`truncated_sky`**: cutting the corners off a sky of triangles gives such a ball, whose hexagons are the triangles and whose pentagons are the five-fold nodes, twelve of
  them (`RH.TwistedNode.two_skies`). `soccer_ball`: the icosahedron's numbers, `12, 30, 20`, and the ball's, `60, 90, 12 + 20`.

So the hexagons of the soccer ball come from pentagon points: each of its twelve pentagons is a node round which the time crystal is twinned.

**Triviality check.** That a turn of 60° about `(111)` takes the face-centred cubic crystal to its twin is classical crystallography, and five such twins about one edge are
the decahedral particles of real metals, whose gap of `7.36°` is `RH.TwistedNode.gap`; Euler's count is classical. New are the statements in the tree's colours and time, and
the join of the twin with the twelve nodes of `two_skies`.

**A reading, not proved here.** In `ColourStack.lean` every coloured step is null, of interval zero (`step_null`), and three of them close into a state of nonzero mass
(`mass_from_pairs`, `baryon_mass`): light trapped into mass. A node of five sectors is a cone, and in gravity in two dimensions of space a cone's missing angle is a point mass.
That the twin node is where light is trapped into mass is Tom's reading; nothing in this file gives a node an energy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open RH.ColourStack RH.ColourGlue RH.EisensteinCount RH.TwistedNode RH.AbcStacking

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq

/-! ## 1. The crystal over its shadow -/

/-- The crystal has a point over the place `v` of the layer at the time `h`. -/
def Over (v : ℤ × ℤ) (h : ℤ) : Prop := ∃ x : Disp, Fcc x ∧ plane x = v ∧ height x = h

/-- **Over each place of the shadow the crystal has the times of one colour**: `h ≡ −colour (mod 3)`. -/
theorem over_iff_tint (v : ℤ × ℤ) (h : ℤ) : Over v h ↔ (h : ZMod 3) = -tint v := by
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    have e := colour_eq_height hx
    have e' : colour x = tint (plane x) := rfl
    rw [e'] at e
    rw [e, neg_neg]
  · intro hh
    have hd : (3 : ℤ) ∣ 2 * h - v.1 - 2 * v.2 := by
      have z : ((2 * h - v.1 - 2 * v.2 : ℤ) : ZMod 3) = 0 := by
        unfold tint at hh
        push_cast at hh ⊢
        linear_combination 2 * hh - (v.1 : ZMod 3) * three_zero
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 z
    obtain ⟨k, hk⟩ := hd
    refine ⟨![k + v.1 + v.2, k + v.2, k], ?_, ?_, ?_⟩
    · unfold Fcc
      simp
      omega
    · unfold plane
      refine Prod.ext ?_ ?_ <;> simp
    · unfold height
      simp
      omega

/-! ## 2. Round a node -/

/-- **Round a node of `k` sectors the crystal comes back with its time multiplied by `(−1)^k`.** -/
theorem node_reverses (k : ℕ) (v : ℤ × ℤ) (h : ℤ) : Over (rot^[k] v) h ↔ Over v ((-1) ^ k * h) := by
  rw [over_iff_tint, over_iff_tint, tint_turns]
  push_cast
  rcases Nat.even_or_odd k with e | o
  · rw [e.neg_one_pow, one_mul, one_mul]
  · rw [o.neg_one_pow]
    constructor
    · intro q
      linear_combination -q
    · intro q
      linear_combination -q

/-- **A five-fold node is a twin**: round it the crystal is its own time reversal, the stacking `ABC` read as `ACB`. -/
theorem five_is_twin (v : ℤ × ℤ) (h : ℤ) : Over (rot^[5] v) h ↔ Over v (-h) := by
  rw [node_reverses]
  norm_num

/-- Round six sectors, the crystal is itself. -/
theorem six_is_crystal (v : ℤ × ℤ) (h : ℤ) : Over (rot^[6] v) h ↔ Over v h := by
  rw [node_reverses]
  norm_num

/-- **The crystal is not its own twin**: over a place of a colour the crystal has no point at the reversed time. -/
theorem not_own_twin {v : ℤ × ℤ} {h : ℤ} (hv : tint v ≠ 0) (hh : Over v h) : ¬Over v (-h) := by
  rw [over_iff_tint] at hh ⊢
  intro q
  apply hv
  have k : (2 : ZMod 3) * tint v = 0 := by
    push_cast at q
    linear_combination hh + q
  have u : ∀ a : ZMod 3, 2 * a = 0 → a = 0 := by decide
  exact u _ k

/-- **A mirror of the layer is a twin too**: the reflection `(p, q) ↦ (q, p)` takes each colour to its anticolour, and the crystal to its time reversal. -/
theorem mirror_is_twin (v : ℤ × ℤ) (h : ℤ) : Over (v.2, v.1) h ↔ Over v (-h) := by
  rw [over_iff_tint, over_iff_tint]
  unfold tint
  push_cast
  constructor <;> intro q <;> linear_combination -q

/-! ## 3. The soccer ball -/

/-- **Every ball of faces with three at each corner**: `Σ (6 − sides) = 12`. -/
theorem ball_faces {Fc : Type*} [Fintype Fc] (sides : Fc → ℕ) {V E : ℕ} (euler : (V : ℤ) - E + Fintype.card Fc = 2) (three : 3 * V = 2 * E)
    (hand : ∑ f, sides f = 2 * E) : ∑ f, (6 - (sides f : ℤ)) = 12 := by
  have h : (∑ f, (sides f : ℤ)) = 2 * E := by exact_mod_cast hand
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have t : (3 : ℤ) * V = 2 * E := by exact_mod_cast three
  linarith

/-- **A ball of pentagons and hexagons has exactly twelve pentagons.** -/
theorem twelve_pentagons {Fc : Type*} [Fintype Fc] (sides : Fc → ℕ) {V E : ℕ} (euler : (V : ℤ) - E + Fintype.card Fc = 2) (three : 3 * V = 2 * E)
    (hand : ∑ f, sides f = 2 * E) (h56 : ∀ f, sides f = 5 ∨ sides f = 6) : (Finset.univ.filter fun f => sides f = 5).card = 12 := by
  have k := ball_faces sides euler three hand
  have e : ∑ f, (6 - (sides f : ℤ)) = ((Finset.univ.filter fun f => sides f = 5).card : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    rcases h56 f with q | q <;> rw [q] <;> norm_num
  rw [e] at k
  exact_mod_cast k

/-- **Cut the corners off a sky of triangles**: each node becomes a face with as many sides as its triangles, each triangle a hexagon, and the
result is a ball with three faces at each corner. With nodes of five and six, the pentagons are the five-fold nodes: twelve of them. -/
theorem truncated_sky {Vx T : Type*} [Fintype Vx] [Fintype T] (deg : Vx → ℕ) {E : ℕ} (euler : (Fintype.card Vx : ℤ) - E + Fintype.card T = 2)
    (tri : 3 * Fintype.card T = 2 * E) (hand : ∑ v, deg v = 2 * E) :
    ((2 * E : ℕ) : ℤ) - (3 * E : ℕ) + Fintype.card (Vx ⊕ T) = 2 ∧ 3 * (2 * E) = 2 * (3 * E) ∧
      ∑ f : Vx ⊕ T, Sum.elim deg (fun _ => 6) f = 2 * (3 * E) ∧
      ((∀ v, deg v = 5 ∨ deg v = 6) → (Finset.univ.filter fun f : Vx ⊕ T => Sum.elim deg (fun _ => 6) f = 5).card = 12) := by
  have h1 : ((2 * E : ℕ) : ℤ) - (3 * E : ℕ) + Fintype.card (Vx ⊕ T) = 2 := by
    rw [Fintype.card_sum]
    push_cast
    linarith
  have h3 : ∑ f : Vx ⊕ T, Sum.elim deg (fun _ => 6) f = 2 * (3 * E) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, smul_eq_mul, hand]
    omega
  refine ⟨h1, by ring, h3, fun h56 => twelve_pentagons _ h1 (by ring) h3 fun f => ?_⟩
  rcases f with v | t
  · exact h56 v
  · right
    rfl

/-- The soccer ball: the icosahedron, twelve nodes of five, thirty edges, twenty triangles, cut to sixty corners, ninety edges, twelve pentagons and twenty
hexagons. -/
theorem soccer_ball : (12 : ℤ) - 30 + 20 = 2 ∧ 3 * 20 = 2 * 30 ∧ 12 * 5 = 2 * 30 ∧ (60 : ℤ) - 90 + (12 + 20) = 2 ∧ 12 * 5 + 20 * 6 = 2 * 90 := by norm_num

end RH.TwinNode

#print axioms RH.TwinNode.over_iff_tint
#print axioms RH.TwinNode.node_reverses
#print axioms RH.TwinNode.five_is_twin
#print axioms RH.TwinNode.six_is_crystal
#print axioms RH.TwinNode.not_own_twin
#print axioms RH.TwinNode.mirror_is_twin
#print axioms RH.TwinNode.ball_faces
#print axioms RH.TwinNode.twelve_pentagons
#print axioms RH.TwinNode.truncated_sky
