import Vendor.Whole.Dec25.AbcStacking.HolePrimon
import Vendor.Whole.Dec24.EisensteinTorus.RhoLattice

/-!
# A five-fold node twists the colours

Tom, 2026-12-25: "tetrathedral palques ->2d hexagon - 5pental twisted nodes".

The close packing seen along `(111)` is the hexagonal layer with its three colours (`ColourStack.lean`). A point of the layer has six triangles round it. Cut one out and close the rest: a node of five sectors, a cone.

* **The twist.** `tint_rot`: a sixth of a turn takes each colour to its anticolour. **`closes_iff`**: so after `k` sectors the colours are back exactly when `k` is even, and **`five_swaps`**: round a node of five sectors a colour comes back as its anticolour.
* **No colouring.** **`node_colours_iff`**: `n` triangles round a point can have all three colours each exactly when `n` is even. **`edge_colours_iff`**: `n` tetrahedra round an edge can have all four colours each exactly when `n` is even. One rim, one reason: five is odd.
* **The gap.** `crystal_edge`: in the crystal two tetrahedra and two octahedra close an edge, four cells, an even number. `gap`: five tetrahedra leave a gap and six do not fit. The gap is `2π − 5 arccos(1/3) = 0.1284 = 7.356°`.
* **The sky.** **`two_skies`**: a sphere of triangles whose nodes have `6` or `5` has exactly twelve of `5`; one whose nodes have `6` or `4`, which keeps the colours at each node, has exactly six of `4`. The least of them are the icosahedron and the octahedron, two stations of the tree's jitterbug (`RH.Jitterbug`).
* **The gas.** `node_six`, **`node_gas`**: a node of `k` sectors has the gas of the primes of `ℤ[ω]` (`HolePrimon.lean`) with `k` in the place of `6`: the node changes how much of the gas there is and not which.

**Triviality check.** `node_colours_iff` is the local half of Heawood's criterion, `two_skies` is Euler's formula; that a pentagon in graphene exchanges the two sublattices is known. New in the tree are the colours of the crystal round the node and the factor `k` of its gas.

What is not here: a node with a dynamics or an energy. In gravity in two space dimensions a cone is a point mass and its missing angle the mass, so a node with an odd number of sixths missing would be a mass that twists colour; that is a reading and no theorem of this file. `docs/DERIVATION_CHAIN_CLEAN.md`
§0.2.5 gives the gap as `7.35° = 7π/72`; `7π/72` is `17.5°`, so the equality there is an error.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedNode

open RH.ColourStack RH.ColourGlue RH.HolePrimon RH.EisensteinTorus RH.EisensteinCount
open Filter Topology Set
open scoped Real

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq instDecidableEqFin Int.instDecidableEq instDecidableEqProd instDecidableEqNat

/-! ## 1. A sixth of a turn -/

/-- **A sixth of a turn of the layer takes each colour to its anticolour.** -/
theorem tint_rot (v : ℤ × ℤ) : tint (rot v) = -tint v := by
  unfold tint rot
  push_cast
  linear_combination (-(v.2 : ZMod 3)) * three_zero

theorem tint_turns (k : ℕ) (v : ℤ × ℤ) : tint (rot^[k] v) = (-1) ^ k * tint v := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', tint_rot, ih, pow_succ]; ring

/-- **The twist.** After `k` sixths of a turn the colours are back exactly when `k` is even. -/
theorem closes_iff (k : ℕ) : (∀ v, tint (rot^[k] v) = tint v) ↔ Even k := by
  constructor
  · intro h
    have h1 := h (1, 0)
    rw [tint_turns] at h1
    rcases Nat.even_or_odd k with e | o
    · exact e
    · exfalso
      rw [o.neg_one_pow] at h1
      revert h1
      decide
  · intro e v
    rw [tint_turns, e.neg_one_pow, one_mul]

/-- **Round a node of five sectors a colour comes back as its anticolour.** -/
theorem five_swaps (v : ℤ × ℤ) : tint (rot^[5] v) = -tint v := by
  rw [tint_turns]
  norm_num

/-! ## 2. No three colours round a five-fold node, no four round five tetrahedra -/

/-- A mark that changes at every step goes round only if the number of steps is even. -/
theorem even_of_toggle {n : ℕ} (b : ZMod n → ZMod 2) (h : ∀ i, b (i + 1) = b i + 1) : Even n := by
  have k : ∀ m : ℕ, b (m : ZMod n) = b 0 + m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, h, ih]; push_cast; ring
  have e := k n
  rw [ZMod.natCast_self] at e
  have z : ((n : ℕ) : ZMod 2) = 0 := by linear_combination -e
  exact (ZMod.natCast_eq_zero_iff_even).1 z

/-- The mark of an even ring. -/
def mark {n : ℕ} (h : Even n) : ZMod n → ZMod 2 := ZMod.castHom h.two_dvd (ZMod 2)

theorem mark_step {n : ℕ} (h : Even n) (i : ZMod n) : mark h (i + 1) = mark h i + 1 := by
  unfold mark
  rw [map_add, map_one]

theorem toggle_three : ∀ c a b r : Fin 3, a ≠ c → b ≠ c → r ≠ c → a ≠ b → (if b = r then (0 : ZMod 2) else 1) = (if a = r then (0 : ZMod 2) else 1) + 1 := by decide

theorem toggle_four : ∀ p q a b r : Fin 4, (p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ r ≠ p ∧ r ≠ q ∧ a ≠ b) →
    (if b = r then (0 : ZMod 2) else 1) = (if a = r then (0 : ZMod 2) else 1) + 1 := by decide

/-- **The three colours of a layer round a point.** `n` triangles meet at a point of the colour `c`, with the colours `r i` on the rim, and each triangle has all three colours. This can be done exactly when `n` is even. -/
theorem node_colours_iff (n : ℕ) : (∃ (c : Fin 3) (r : ZMod n → Fin 3), ∀ i, r i ≠ c ∧ r i ≠ r (i + 1)) ↔ Even n := by
  constructor
  · rintro ⟨c, r, h⟩
    exact even_of_toggle (fun i => if r i = r 0 then 0 else 1) fun i => toggle_three c (r i) (r (i + 1)) (r 0) (h i).1 (h (i + 1)).1 (h 0).1 (h i).2
  · intro h
    refine ⟨0, fun i => if mark h i = 0 then 1 else 2, fun i => ?_⟩
    have k : ∀ x : ZMod 2, (if x = 0 then (1 : Fin 3) else 2) ≠ 0 ∧ (if x = 0 then (1 : Fin 3) else 2) ≠ (if x + 1 = 0 then 1 else 2) := by decide
    simp only [mark_step]
    exact k _

/-- **The four colours of a packing of tetrahedra round an edge.** `n` tetrahedra share an edge with the colours `p`, `q` at its ends, and each has all four colours. This can be done exactly when `n` is even. -/
theorem edge_colours_iff (n : ℕ) : (∃ (p q : Fin 4) (r : ZMod n → Fin 4), p ≠ q ∧ ∀ i, r i ≠ p ∧ r i ≠ q ∧ r i ≠ r (i + 1)) ↔ Even n := by
  constructor
  · rintro ⟨p, q, r, hpq, h⟩
    exact even_of_toggle (fun i => if r i = r 0 then 0 else 1) fun i =>
      toggle_four p q (r i) (r (i + 1)) (r 0) ⟨hpq, (h i).1, (h i).2.1, (h (i + 1)).1, (h (i + 1)).2.1, (h 0).1, (h 0).2.1, (h i).2.2⟩
  · intro h
    refine ⟨0, 1, fun i => if mark h i = 0 then 2 else 3, by decide, fun i => ?_⟩
    have k : ∀ x : ZMod 2, (if x = 0 then (2 : Fin 4) else 3) ≠ 0 ∧ (if x = 0 then (2 : Fin 4) else 3) ≠ 1 ∧
        (if x = 0 then (2 : Fin 4) else 3) ≠ (if x + 1 = 0 then 2 else 3) := by decide
    simp only [mark_step]
    exact k _

/-! ## 3. The gap -/

/-- The angle between two faces of a tetrahedron. -/
def tet : ℝ := Real.arccos (1 / 3)

/-- **In the close-packed crystal the edges close**: two tetrahedra and two octahedra. -/
theorem crystal_edge : 2 * tet + 2 * Real.arccos (-(1 / 3)) = 2 * π := by
  rw [Real.arccos_neg, tet]
  ring

theorem cos_fifth : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (1 / 8) * h5

/-- **Five tetrahedra leave a gap and six do not fit.** -/
theorem gap : 5 * tet < 2 * π ∧ 2 * π < 6 * tet := by
  have hpi := Real.pi_pos
  constructor
  · have h : tet < 2 * π / 5 := by
      rw [tet, ← Real.arccos_cos (x := 2 * π / 5) (by positivity) (by linarith), cos_fifth]
      refine Real.arccos_lt_arccos ?_ ?_ ?_
      · have : 1 ≤ √5 := Real.one_le_sqrt.2 (by norm_num)
        linarith
      · have : √5 < 7 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      · norm_num
    linarith
  · have h : π / 3 < tet := by
      rw [tet, ← Real.arccos_cos (x := π / 3) (by positivity) (by linarith), Real.cos_pi_div_three]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    linarith

/-! ## 4. Closing the layer into a sky -/

/-- **The nodes of a sky.** A sphere of triangles with `deg v` of them at the node `v` has `Σ (6 − deg v) = 12`. -/
theorem sky_nodes {V : Type*} [Fintype V] (deg : V → ℕ) {E F : ℕ} (euler : (Fintype.card V : ℤ) - E + F = 2) (tri : 3 * F = 2 * E) (hand : ∑ v, deg v = 2 * E) :
    ∑ v, (6 - (deg v : ℤ)) = 12 := by
  have h : (∑ v, (deg v : ℤ)) = 2 * E := by exact_mod_cast hand
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have t : (3 : ℤ) * F = 2 * E := by exact_mod_cast tri
  linarith

/-- With one other kind of node, of `d` triangles, there are `12/(6 − d)` of them. -/
theorem sky_count {V : Type*} [Fintype V] (deg : V → ℕ) {E F d : ℕ} (euler : (Fintype.card V : ℤ) - E + F = 2) (tri : 3 * F = 2 * E) (hand : ∑ v, deg v = 2 * E)
    (hd : d ≠ 6) (h : ∀ v, deg v = 6 ∨ deg v = d) : (6 - (d : ℤ)) * (Finset.univ.filter fun v => deg v = d).card = 12 := by
  rw [← sky_nodes deg euler tri hand, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases h v with k | k
  · rw [k, if_neg (fun q => hd q.symm)]
    norm_num
  · rw [k, if_pos rfl, mul_one]

/-- **A sky of five-fold nodes has twelve, each a twist; a sky that keeps the three colours, of four-fold nodes, has six.** -/
theorem two_skies {V : Type*} [Fintype V] (deg : V → ℕ) {E F : ℕ} (euler : (Fintype.card V : ℤ) - E + F = 2) (tri : 3 * F = 2 * E) (hand : ∑ v, deg v = 2 * E) :
    ((∀ v, deg v = 6 ∨ deg v = 5) → (Finset.univ.filter fun v => deg v = 5).card = 12) ∧
    ((∀ v, deg v = 6 ∨ deg v = 4) → (Finset.univ.filter fun v => deg v = 4).card = 6) := by
  constructor
  · intro h
    have k := sky_count deg euler tri hand (by norm_num) h
    push_cast at k
    omega
  · intro h
    have k := sky_count deg euler tri hand (by norm_num) h
    push_cast at k
    omega

/-! ## 5. The gas of a node -/

/-- The heat of one sixth of the layer, without the node. -/
def sector (y : ℝ) : ℝ := ∑' v : ℕ × ℕ, heat y ((v.1 : ℤ) + 1, (v.2 : ℤ))

/-- The heat of a node of `k` sectors: the node, and the sectors one after the other. -/
def node (k : ℕ) (y : ℝ) : ℝ := 1 + ∑ j : Fin k, ∑' v : ℕ × ℕ, heat y (rot^[j] ((v.1 : ℤ) + 1, (v.2 : ℤ)))

theorem heat_turns (k : ℕ) (y : ℝ) (v : ℤ × ℤ) : heat y (rot^[k] v) = heat y v := by
  unfold heat
  rw [show quad (rot^[k] v) = quad v from form_rot_iter k v]

theorem node_eq (k : ℕ) (y : ℝ) : node k y = 1 + k * sector y := by
  unfold node sector
  simp only [heat_turns]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Six sectors are the layer.** -/
theorem node_six {y : ℝ} (hy : 0 < y) : node 6 y = layer y := by
  have hs := summable_heat hy
  have h0 : heat y (0, 0) = 1 := by simp [heat, quad]
  have h1 : ∑' q : Fin 6 × (ℕ × ℕ), heat y (sixFold q) = ∑' z : ℤ × ℤ, if z = (0, 0) then 0 else heat y z := by
    rw [← sixFold_injective.tsum_eq (f := fun z : ℤ × ℤ => if z = (0, 0) then 0 else heat y z)]
    · exact tsum_congr fun q => (if_neg (sixFold_ne_zero q)).symm
    · intro z hz
      obtain ⟨q, hq⟩ := sixFold_surj z fun k => hz (if_pos k)
      exact ⟨q, hq⟩
  have h2 : Summable fun q : Fin 6 × (ℕ × ℕ) => heat y (sixFold q) := hs.comp_injective sixFold_injective
  rw [layer, hs.tsum_eq_add_tsum_ite (0, 0), h0, ← h1, h2.tsum_prod, tsum_fintype]
  rfl

/-- **The six of the gas is the hexagon.** A node of `k` sectors has the gas of the primes of `ℤ[ω]` with `k` in the place of `6`. -/
theorem node_gas (k : ℕ) {s : ℂ} (hs : 1 < s.re) : HasMellin (fun t : ℝ => ((node k (√3 * t) : ℝ) : ℂ) - 1) s
    (k * Complex.Gamma s * (unit : ℂ) ^ (-s) * NumberField.dedekindZeta K s) := by
  have h := pair.hasMellin (s := s) hs
  have h2 := hasMellin_const_smul h.1 ((k : ℂ) / 6)
  rw [h.2, gas hs, smul_eq_mul] at h2
  have e : ∀ t ∈ Ioi (0 : ℝ), ((node k (√3 * t) : ℝ) : ℂ) - 1 = ((k : ℂ) / 6) • (pair.f t - pair.f₀) := fun t ht => by
    have hy : 0 < √3 * t := mul_pos root3.1 ht
    have k1 := node_six hy
    rw [node_eq] at k1
    show _ = ((k : ℂ) / 6) • (((bright t : ℝ) : ℂ) - 1)
    rw [bright_layer, ← k1, node_eq, smul_eq_mul]
    push_cast
    ring
  refine ⟨h2.1.congr_fun (fun t ht => ?_) measurableSet_Ioi, ?_⟩
  · simp only
    rw [e t ht]
  · rw [RH.BerryKeating.Theta.mellin_congr_pos (fun t ht => e t ht), h2.2]
    ring

end RH.TwistedNode

#print axioms RH.TwistedNode.tint_rot
#print axioms RH.TwistedNode.closes_iff
#print axioms RH.TwistedNode.five_swaps
#print axioms RH.TwistedNode.node_colours_iff
#print axioms RH.TwistedNode.edge_colours_iff
#print axioms RH.TwistedNode.crystal_edge
#print axioms RH.TwistedNode.gap
#print axioms RH.TwistedNode.two_skies
#print axioms RH.TwistedNode.node_six
#print axioms RH.TwistedNode.node_gas
