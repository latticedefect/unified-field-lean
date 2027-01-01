import Vendor.Whole.Jan01.LightVortex.TwoPasses
import Vendor.Whole.Dec26.TwinNode.TrappedLight
import Vendor.Whole.Dec29.RicciMirror.RicciMirror

/-!
# Why two passes bring the phase back: a pass is the mirror, and a mirror twice is nothing

Tom, 2027-01-01: "now find why two passes bring the phase back", "dude we have it, search", "the mirror", "its everywhere".

**What the tree had, and it is the reason.**
* `RH.TwinNode` (26 December; Tom: "this is really just about trapping light into mass"). The mirror of the layer takes the crystal to its own time reversal (`mirror_is_twin`), and so does a round of a five-fold node: a node of `k` sectors multiplies the crystal's time by `(−1)^k` (`node_reverses`), and twice round it is itself (`twice_round`). A step of light sent round one comes back as the step that goes down in time, and the two together have a mass (`light_into_mass`).
* `RH.HalfTurns`: the swaps `a ↔ 1/a` all over the tree, a hole's two horizons, the universe's two sheets, Fricke, Frobenius, `s ↦ 1 − s`, the jitterbug's mirror, are three half-turns of the sky, and each squares to `−1` on a spinor (`quaternion_relations`).
* `RH.RicciMirror` (29 December): on the network of every prime `p ≥ 5` the mirror is `j ↦ j^p`, and done twice it is the identity (`mirror_mirror`). That is the rule of two passes with `p` in the place of 12.
* The thesis, ch. 12 §12.1.3b: "every factor of 2 in the framework is this time mirror".

**1. The mirror.** **`mirror_is_half_turn`**: the crystal's half-turn `(x₀, x₁, x₂) ↦ (−x₀, −x₂, −x₁)`, which is the jitterbug's mirror (`RH.HalfTurns.halfTurn`), reverses the time and is a mirror of the layer. So one move is a mirror to who sees the shadow, and a turn by `180°` to who sees the crystal; done twice it is nothing, and on a spinor it is `−1`. **`prime_mirror`**: on the network of a prime `p` the mirror is the `p`-th power and `(j^p)^p = j`. **`every_node_twice`**: twice round a node of any number of sectors the crystal is itself.

**2. 11 and 13 are the two kinds of node.** A wave with the phase `z` for each unit of time goes, round a node, to the wave with `z` or with `z⁻¹` (`node_phase`).
* **`node_is_twelvefold_iff`**: the node does to the wave what the twelvefold does exactly if 11 of the phase close, for an even node, and exactly if 13 close, for an odd one. So in `143 = 11 · 13` the 13 is what the mirror sends back in time and the 11 what it leaves.

**3. The electron's two components are light and its mirror image in time.** `TwoPasses.lean` has two components and does not say of what.
* **`pair_is_light_and_return`**: for every phase of which 143 close the pair `(z, z^12)` is a common phase times `(v, v⁻¹)`, a wave and the same wave backward in time, and a pass exchanges the two.
* **`steps_of_the_pair`**: on the crystal these are the step of light up and its return round a five-fold node, which together have the interval `−4`.
* **`electron_is_trapped_light`**: for the electron's round the two are different, and every turn that exchanges them has the square `−1`.

**What it teaches.** The sign of the electron's spinor and its mass have one source, the mirror in time. Light that is mirrored once is a pair; mirrored twice it is itself, and the spinor has the sign `−1`, because what the shadow sees as a mirror is a half-turn.

**What does not come out.** That a pass through the twelve contacts is this mirror: here it is said for which phases the two do the same. Why a pass takes a phase twelvefold is still put in; at a prime `p` the `p`-th power comes with the field, and 12 is not a prime. There is no dynamics that catches light at a node (`TrappedLight.lean` says so too). A quark's spin is not touched.

**Triviality check.** `every_node_twice` is `node_reverses` at `2k`, and `mirror_is_half_turn` is coordinates. `pair_is_light_and_return` is `two_hands` written as a matrix. The content is the join: the flip of the 143, the crystal's mirror, and the half-turn are one move.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix RH.TwinNode RH.ColourStack

/-! ## 1. The mirror -/

/-- The crystal's half-turn about the axis `(0, 1, −1)`. -/
def timeMirror (x : Disp) : Disp := ![-x 0, -x 2, -x 1]

/-- **The mirror of the layer is a half-turn of the crystal**: it is the jitterbug's mirror, keeps the crystal, reverses the time, and on the layer it is a mirror, `(p, q) ↦ (−p − q, q)`. Twice it is nothing; as a move of space it has determinant one; and the half-turns are `−1`, squared, on a spinor. -/
theorem mirror_is_half_turn (x : Disp) (hx : Fcc x) :
    (fun i => ((timeMirror x i : ℤ) : ℝ)) = RH.HalfTurns.halfTurn (fun i => (x i : ℝ)) ∧ Fcc (timeMirror x) ∧ height (timeMirror x) = -height x ∧
      RH.ColourStack.plane (timeMirror x) = (-(RH.ColourStack.plane x).1 - (RH.ColourStack.plane x).2, (RH.ColourStack.plane x).2) ∧ timeMirror (timeMirror x) = x ∧
      (!![-1, 0, 0; 0, 0, -1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ x = timeMirror x ∧ (!![-1, 0, 0; 0, 0, -1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 ∧
      RH.HalfTurns.crossM * RH.HalfTurns.crossM = -1 := by
  have c0 : timeMirror x 0 = -x 0 := rfl
  have c1 : timeMirror x 1 = -x 2 := rfl
  have c2 : timeMirror x 2 = -x 1 := rfl
  unfold Fcc at hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [det_fin_three]; rfl, by ext i j; fin_cases i <;> fin_cases j <;> simp [RH.HalfTurns.crossM, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · funext i; fin_cases i <;> simp [timeMirror, RH.HalfTurns.halfTurn]
  · unfold Fcc; rw [c0, c1, c2]; omega
  · unfold height; rw [c0, c1, c2]; omega
  · unfold RH.ColourStack.plane; rw [c0, c1, c2]; refine Prod.ext ?_ ?_ <;> simp <;> ring
  · funext i; fin_cases i <;> simp [timeMirror]
  · funext i; fin_cases i <;> simp [timeMirror, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

open ModularCurve AlgebraicCurve RH.PastExtremal RH.PastExtremal.HeckeMatrix in
/-- **On the network of every prime the mirror is the `p`-th power, and two of them bring every place back**: `RH.RicciMirror.mirror_mirror`, the rule of two passes with `p` in the place of 12. -/
theorem prime_mirror {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharP K p] (hp5 : 5 ≤ p) (x : ↥(ssPlaces p 1 K)) :
    jv (RH.RicciMirror.mirror hp5 x) = jv x ^ p ∧ (jv x ^ p) ^ p = jv x :=
  ⟨RH.RicciMirror.jv_mirror hp5 x, by rw [← RH.RicciMirror.jv_mirror hp5 x, ← RH.RicciMirror.jv_mirror hp5, RH.RicciMirror.mirror_mirror]⟩

/-- **Twice round any node the crystal is itself.** -/
theorem every_node_twice (k : ℕ) (v : ℤ × ℤ) (h : ℤ) : RH.TwinNode.Over (RH.EisensteinCount.rot^[2 * k] v) h ↔ RH.TwinNode.Over v h := by
  rw [node_reverses, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ## 2. The two kinds of node -/

/-- **Round a node a wave in time keeps its phase or has it turned over**: `z^h` at the time the node gives is `z^h` for an even node and `(z⁻¹)^h` for an odd one. -/
theorem node_phase (z : ℂ) (k : ℕ) (h : ℤ) : z ^ ((-1) ^ k * h) = if Even k then z ^ h else (z⁻¹) ^ h := by
  split_ifs with e
  · rw [e.neg_one_pow, one_mul]
  · rw [(Nat.not_even_iff_odd.1 e).neg_one_pow, neg_one_mul, _root_.zpow_neg, _root_.inv_zpow]

/-- **The node does what the twelvefold does**: for an even node exactly if 11 of the phase close, and for an odd one, as the five-fold, exactly if 13 do. -/
theorem node_is_twelvefold_iff {z : ℂ} (hz : z ≠ 0) (k : ℕ) : (∀ h : ℤ, (z ^ 12) ^ h = z ^ ((-1) ^ k * h)) ↔ if Even k then z ^ 11 = 1 else z ^ 13 = 1 := by
  simp only [node_phase]
  split_ifs with e
  · rw [← same_hand_iff hz]
    exact ⟨fun h => by simpa using h 1, fun h j => by rw [h]⟩
  · rw [← other_hand_iff hz]
    exact ⟨fun h => by simpa using h 1, fun h j => by rw [h]⟩

/-! ## 3. Light and its return -/

/-- **The pair of a phase and its twelvefold is a wave and its return in time**, times a common phase; and a pass exchanges the two. -/
theorem pair_is_light_and_return {z : ℂ} (hz : z ^ 143 = 1) : ∃ u v : ℂ, u ^ 11 = 1 ∧ v ^ 13 = 1 ∧ v = z ^ 66 ∧ both z = u • diagonal ![v, v⁻¹] ∧ both z ^ 12 = u • diagonal ![v⁻¹, v] := by
  have z0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
  have h144 : z ^ 144 = z := by rw [show 144 = 143 + 1 from rfl, pow_succ, hz, one_mul]
  have a : z = z ^ 78 * z ^ 66 := by rw [← pow_add, h144]
  have b : z ^ 12 = z ^ 78 * (z ^ 66)⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ z0), ← pow_add]
  refine ⟨z ^ 78, z ^ 66, ?_, ?_, rfl, ?_, ?_⟩
  · rw [← pow_mul, show 78 * 11 = 143 * 6 from rfl, pow_mul, hz, one_pow]
  · rw [← pow_mul, show 66 * 13 = 143 * 6 from rfl, pow_mul, hz, one_pow]
  · rw [both, ← diagonal_smul]; congr 1; funext i
    fin_cases i
    · exact a
    · exact b
  · rw [both_pass hz, ← diagonal_smul]; congr 1; funext i
    fin_cases i
    · exact b
    · exact a

/-- **On the crystal the two are a step of light and its return round a five-fold node**: the first has the phase `v` and the second `v⁻¹`, both are light, and together they are not: the interval is `−4`. -/
theorem steps_of_the_pair (v : ℂ) : ∀ x ∈ steps.filter (fun x => height x = 1), ∃ y ∈ steps.filter (fun x => height x = -1),
    plane y = RH.EisensteinCount.rot^[5] (plane x) ∧ v ^ height x = v ∧ v ^ height y = v⁻¹ ∧ RH.ColourStack.interval x = 0 ∧ RH.ColourStack.interval y = 0 ∧ RH.ColourStack.interval (x + y) = -4 := by
  intro x hx
  obtain ⟨y, hy, h1, h2, h3, -, -, -, h4⟩ := light_into_mass x hx
  refine ⟨y, hy, h1, ?_, ?_, h2, h3, h4⟩
  · rw [(Finset.mem_filter.1 hx).2, zpow_one]
  · rw [(Finset.mem_filter.1 hy).2, _root_.zpow_neg_one]

/-- **The electron is such a pair, and its two are different**: so every turn that exchanges light with its return has the square `−1`. -/
theorem electron_is_trapped_light : ∃ u v : ℂ, u ^ 11 = 1 ∧ v ^ 13 = 1 ∧ both (roundTurn 428) = u • diagonal ![v, v⁻¹] ∧ v ≠ v⁻¹ ∧
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 → A * diagonal ![v, v⁻¹] = diagonal ![v⁻¹, v] * A → A * A = -1 := by
  obtain ⟨u, v, hu, hv, e, h, -⟩ := pair_is_light_and_return ((roundTurn_pow 428 143).2 (by norm_num))
  have v0 : v ≠ 0 := by rw [e]; exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have ne : v ≠ v⁻¹ := fun k => by
    have s : v * v = 1 := by nth_rewrite 2 [k]; exact mul_inv_cancel₀ v0
    have t : roundTurn 428 ^ 132 = 1 := by rw [show 132 = 66 + 66 from rfl, pow_add, ← e, s]
    have := (roundTurn_pow _ _).1 t
    omega
  exact ⟨u, v, hu, hv, h, ne, fun A hA hp => by rw [exchange_squares ne hp, hA, neg_smul, one_smul]⟩

end RH.LightVortex

end

#print axioms RH.LightVortex.mirror_is_half_turn
#print axioms RH.LightVortex.prime_mirror
#print axioms RH.LightVortex.every_node_twice
#print axioms RH.LightVortex.node_phase
#print axioms RH.LightVortex.node_is_twelvefold_iff
#print axioms RH.LightVortex.pair_is_light_and_return
#print axioms RH.LightVortex.steps_of_the_pair
#print axioms RH.LightVortex.electron_is_trapped_light
