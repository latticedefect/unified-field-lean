import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Nov18.JitterbugStates
import Definitions.Def_RH_Lattice_Octavians

/-!
# The seven colours of the plane are the seven points of the Fano plane

The Hadwiger–Nelson problem: how many colours keep points at distance one apart in the plane? The answer is seven.

**Used by name.** The Eisenstein integers `EZ`, their norm and their six units `U6` (`RH.JitterbugStates.Hex`), `normSq_eis`
(`RH.JitterbugStates`), and `RH.Connect.Octavians.fanoLines`, the seven lines of the tree's octonion multiplication.

**Proved here.**
* `colour : EZ →+* ZMod 7`, `ω ↦ 2`: reduction at the prime of norm 7. Two different points of one colour are at squared distance at
  least 7 (`same_colour_far`); the six neighbours of a point carry the six other colours, once each (`neighbours`).
* `seven_suffice`: a colouring of `ℂ` by `ZMod 7` with no two points of one colour at distance one; `plane_le_seven`, the same for the
  chromatic number of the unit-distance graph of the Euclidean plane.
* `corner_colours`: three cells that touch pairwise carry the colours `c + {1, 2, 4}` or `c − {1, 2, 4}`: the squares modulo 7, or
  their negatives. `corners_are_fano`: each of the two families is the tree's Fano plane, after a relabelling of the seven colours.

**Cited.** `HadwigerNelson` is the statement of OpenAI's `Erdos508.HadwigerNelsonProblem` (github.com/openai/math, 2026-12-09, Lean
v4.34.1): the chromatic number of the plane is seven. Its lower half, that six colours fail, is their proof and is not built here.
`six_fail` and `all_seven_used` are what it gives: every colouring of the plane with seven colours uses all seven.
-/

set_option autoImplicit false

namespace RH.PlaneSeven

open RH.JitterbugStates RH.JitterbugStates.Hex

/-! ## The colours: the residue field at the prime of norm 7 -/

/-- The colour of `a + bω` is `a + 2b` modulo 7. It is a ring homomorphism, because `2² + 2 + 1 = 7`. -/
def colour : EZ →+* ZMod 7 where
  toFun z := (z.re : ZMod 7) + 2 * (z.im : ZMod 7)
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp only [EZ.add_re, EZ.add_im]; push_cast; ring
  map_mul' z w := by
    have h7 : (7 : ZMod 7) = 0 := by decide
    simp only [EZ.mul_re, EZ.mul_im]
    push_cast
    linear_combination (-(z.im : ZMod 7) * (w.im : ZMod 7)) * h7

theorem colour_apply (z : EZ) : colour z = (z.re : ZMod 7) + 2 * (z.im : ZMod 7) := rfl

/-- A point of colour zero has norm divisible by 7. -/
theorem seven_dvd_norm {z : EZ} (h : colour z = 0) : (7 : ℤ) ∣ EZ.norm z := by
  have h7 : (7 : ZMod 7) = 0 := by decide
  rw [colour_apply] at h
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd (EZ.norm z) 7).1 ?_
  simp only [EZ.norm]
  push_cast
  linear_combination ((z.re : ZMod 7) - 3 * (z.im : ZMod 7)) * h + ((z.im : ZMod 7) ^ 2) * h7

/-- **Two different lattice points of one colour are at squared distance at least 7.** -/
theorem same_colour_far {z w : EZ} (h : colour z = colour w) (hne : z ≠ w) : 7 ≤ EZ.norm (z - w) := by
  have h0 : colour (z - w) = 0 := by rw [map_sub, h, sub_self]
  have hpos : 0 < EZ.norm (z - w) :=
    lt_of_le_of_ne (EZ.norm_nonneg _) fun h' => hne (sub_eq_zero.1 (EZ.norm_eq_zero.1 h'.symm))
  exact Int.le_of_dvd hpos (seven_dvd_norm h0)

/-- **One and six**: the six units go to the six nonzero colours, once each, so the six neighbours of a cell carry the six other
colours. -/
theorem neighbours : U6.image colour = Finset.univ.erase 0 ∧ Set.InjOn colour (U6 : Set EZ) := by
  constructor
  · decide
  · have h : ∀ x ∈ U6, ∀ y ∈ U6, colour x = colour y → x = y := by decide
    exact fun x hx y hy => h x hx y hy

/-! ## The corners: two Fano planes -/

/-- The colours at a corner of the first hand: `c` plus the squares `1, 2, 4` modulo 7. -/
def squares (c : ZMod 7) : Finset (ZMod 7) := {c + 1, c + 2, c + 4}

/-- The colours at a corner of the other hand: `c` minus the squares. -/
def nonsquares (c : ZMod 7) : Finset (ZMod 7) := {c - 1, c - 2, c - 4}

/-- `1, 2, 4` are the nonzero squares modulo 7, and `−1` is not one: there are two hands. -/
theorem squares_zero : squares 0 = (Finset.univ.erase (0 : ZMod 7)).image (· ^ 2) ∧ Disjoint (squares 0) (nonsquares 0) := by
  decide

theorem corner_zero : ∀ u ∈ U6, ∀ v ∈ U6, v - u ∈ U6 →
    (∃ c, ({0, colour u, colour v} : Finset (ZMod 7)) = squares c) ∨ (∃ c, ({0, colour u, colour v} : Finset (ZMod 7)) = nonsquares c) := by
  decide

theorem mem_U6 {z : EZ} : z ∈ U6 ↔ EZ.norm z = 1 := by
  rw [← S_one, mem_S]; norm_num

theorem image_add_squares (a c : ZMod 7) : (squares c).image (a + ·) = squares (a + c) := by
  simp [squares, Finset.image_insert, add_assoc]

theorem image_add_nonsquares (a c : ZMod 7) : (nonsquares c).image (a + ·) = nonsquares (a + c) := by
  simp [nonsquares, Finset.image_insert, add_sub_assoc]

/-- **Three cells that touch pairwise carry `c + {1, 2, 4}` or `c − {1, 2, 4}`.** -/
theorem corner_colours {x y z : EZ} (hxy : EZ.norm (y - x) = 1) (hxz : EZ.norm (z - x) = 1) (hyz : EZ.norm (z - y) = 1) :
    (∃ c, ({colour x, colour y, colour z} : Finset (ZMod 7)) = squares c) ∨
      (∃ c, ({colour x, colour y, colour z} : Finset (ZMod 7)) = nonsquares c) := by
  have himg : ({colour x, colour y, colour z} : Finset (ZMod 7)) =
      ({0, colour (y - x), colour (z - x)} : Finset (ZMod 7)).image (colour x + ·) := by
    simp [Finset.image_insert]
  have hd : (z - x) - (y - x) ∈ U6 := mem_U6.2 (by rw [sub_sub_sub_cancel_right]; exact hyz)
  rcases corner_zero _ (mem_U6.2 hxy) _ (mem_U6.2 hxz) hd with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact Or.inl ⟨colour x + c, by rw [himg, hc, image_add_squares]⟩
  · exact Or.inr ⟨colour x + c, by rw [himg, hc, image_add_nonsquares]⟩

/-- The relabelling of the seven colours that carries the corners of the first hand to the octonion lines. -/
def relabel : ZMod 7 → Fin 7 := ![4, 0, 1, 3, 2, 5, 6]

/-- The relabelling for the other hand: the first one after `c ↦ −c`. -/
def relabel' (c : ZMod 7) : Fin 7 := relabel (-c)

/-- **The corners of each hand are the tree's Fano plane**: a relabelling of the seven colours takes the seven corner triples onto the
seven lines of the octonion multiplication. -/
theorem corners_are_fano :
    Function.Bijective relabel ∧ Function.Bijective relabel' ∧
      Finset.univ.image (fun c => (squares c).image relabel) = (RH.Connect.Octavians.fanoLines.map List.toFinset).toFinset ∧
      Finset.univ.image (fun c => (nonsquares c).image relabel') = (RH.Connect.Octavians.fanoLines.map List.toFinset).toFinset := by
  decide

/-! ## Seven colours suffice -/

/-- A triangle of side one is covered by the discs of squared radius `1/3` about its corners. -/
theorem triangle_cover {u v : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) (hu : u ≤ 1) :
    jnorm u v ≤ 1 / 3 ∨ jnorm (u - 1) v ≤ 1 / 3 ∨ jnorm (u - 1) (v - 1) ≤ 1 / 3 := by
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨e, he, e1, e2, e3⟩ : ∃ e : ℝ, 0 < e ∧ 1 / 3 + e ≤ jnorm u v ∧ 1 / 3 + e ≤ jnorm (u - 1) v ∧ 1 / 3 + e ≤ jnorm (u - 1) (v - 1) := by
    refine ⟨min (jnorm u v) (min (jnorm (u - 1) v) (jnorm (u - 1) (v - 1))) - 1 / 3, ?_, ?_, ?_, ?_⟩
    · have := lt_min h1 (lt_min h2 h3); linarith
    · have := min_le_left (jnorm u v) (min (jnorm (u - 1) v) (jnorm (u - 1) (v - 1))); linarith
    · have := (min_le_right (jnorm u v) (min (jnorm (u - 1) v) (jnorm (u - 1) (v - 1)))).trans (min_le_left _ _); linarith
    · have := (min_le_right (jnorm u v) (min (jnorm (u - 1) v) (jnorm (u - 1) (v - 1)))).trans (min_le_right _ _); linarith
  have w1 := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 hu)
  have w2 := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 huv)
  have w3 := mul_le_mul_of_nonneg_left e3 hv
  have key : (1 - u) * jnorm u v + (u - v) * jnorm (u - 1) v + v * jnorm (u - 1) (v - 1) =
      (1 - u) * (u - v) + (1 - u) * v + (u - v) * v := by unfold jnorm; ring
  nlinarith [sq_nonneg (1 - u - (u - v)), sq_nonneg (1 - u - v), sq_nonneg (u - v - v)]

theorem jnorm_comm (x y : ℝ) : jnorm x y = jnorm y x := by unfold jnorm; ring

/-- The point of the plane at `a + bω`. -/
noncomputable def pt (z : EZ) : ℂ := eis z.re z.im

theorem eis_sub (x y x' y' : ℝ) : eis x y - eis x' y' = eis (x - x') (y - y') := by
  simp only [eis]; push_cast; ring

theorem normSq_pt_sub (z w : EZ) : Complex.normSq (pt z - pt w) = (EZ.norm (z - w) : ℝ) := by
  rw [pt, pt, eis_sub, normSq_eis, sub_eq_add_neg z w]
  simp only [EZ.norm, jnorm, EZ.add_re, EZ.add_im, EZ.neg_re, EZ.neg_im]
  push_cast; ring

theorem exists_eis (z : ℂ) : ∃ x y : ℝ, z = eis x y := by
  have h3 := sqrt3_sq
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨z.re + z.im / Real.sqrt 3, 2 * z.im / Real.sqrt 3, ?_⟩
  apply Complex.ext
  · simp [eis, ω]; field_simp; ring
  · simp [eis, ω]; field_simp

/-- **Every point of the plane is within squared distance `1/3` of a lattice point.** -/
theorem cover (z : ℂ) : ∃ l : EZ, Complex.normSq (z - pt l) ≤ 1 / 3 := by
  obtain ⟨x, y, rfl⟩ := exists_eis z
  have hx0 := Int.floor_le x
  have hx1 := (Int.lt_floor_add_one x).le
  have hy0 := Int.floor_le y
  have hy1 := (Int.lt_floor_add_one y).le
  have out : ∀ i j : ℤ, jnorm (x - ⌊x⌋ - i) (y - ⌊y⌋ - j) ≤ 1 / 3 → ∃ l : EZ, Complex.normSq (eis x y - pt l) ≤ 1 / 3 := by
    intro i j h
    refine ⟨⟨⌊x⌋ + i, ⌊y⌋ + j⟩, ?_⟩
    rw [pt, eis_sub, normSq_eis]
    push_cast
    rwa [← sub_sub, ← sub_sub]
  rcases le_total (y - ⌊y⌋) (x - ⌊x⌋) with h | h
  · rcases triangle_cover (by linarith) h (by linarith) with h | h | h
    · exact out 0 0 (by simpa using h)
    · exact out 1 0 (by simpa using h)
    · exact out 1 1 (by simpa using h)
  · rcases triangle_cover (by linarith) h (by linarith) with h | h | h
    · exact out 0 0 (by rw [jnorm_comm]; simpa using h)
    · exact out 0 1 (by rw [jnorm_comm]; simpa using h)
    · exact out 1 1 (by rw [jnorm_comm]; simpa using h)

theorem norm_le_of_normSq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : Complex.normSq z ≤ r ^ 2) : ‖z‖ ≤ r := by
  rw [Complex.normSq_eq_norm_sq] at h
  exact le_of_sq_le_sq h hr |> id

/-- **Seven colours suffice**, and the seven colours are the residue field of the Eisenstein integers at the prime of norm 7. -/
theorem seven_suffice : ∃ c : ℂ → ZMod 7, ∀ z w : ℂ, ‖z - w‖ = 1 → c z ≠ c w := by
  choose cell hcell using cover
  refine ⟨fun z => colour (cell ((4 / 3 : ℝ) * z)), fun z w hzw hc => ?_⟩
  set Z : ℂ := (4 / 3 : ℝ) * z
  set W : ℂ := (4 / 3 : ℝ) * w
  have hZW : ‖Z - W‖ = 4 / 3 := by
    rw [← mul_sub, norm_mul, hzw, Complex.norm_real]; norm_num
  have hZ : ‖Z - pt (cell Z)‖ ≤ 3 / 5 := norm_le_of_normSq (by norm_num) ((hcell Z).trans (by norm_num))
  have hW : ‖W - pt (cell W)‖ ≤ 3 / 5 := norm_le_of_normSq (by norm_num) ((hcell W).trans (by norm_num))
  by_cases hsame : cell Z = cell W
  · rw [← hsame] at hW
    have := norm_sub_le (Z - pt (cell Z)) (W - pt (cell Z))
    rw [sub_sub_sub_cancel_right] at this
    linarith
  · have hfar : (7 : ℝ) ≤ ‖pt (cell Z) - pt (cell W)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, normSq_pt_sub]
      exact_mod_cast same_colour_far hc hsame
    have hle : ‖pt (cell Z) - pt (cell W)‖ ≤ 38 / 15 := by
      have e : pt (cell Z) - pt (cell W) = (Z - W) - (Z - pt (cell Z)) + (W - pt (cell W)) := by ring
      rw [e]
      have h1 := norm_add_le ((Z - W) - (Z - pt (cell Z))) (W - pt (cell W))
      have h2 := norm_sub_le (Z - W) (Z - pt (cell Z))
      linarith
    nlinarith [norm_nonneg (pt (cell Z) - pt (cell W))]

/-! ## The chromatic number of the plane -/

/-- The graph on the Euclidean plane joining points at distance one (the definition of Formal Conjectures' Erdős problem 508, which
OpenAI's theorem uses). -/
def unitDistanceGraph (V : Set (EuclideanSpace ℝ (Fin 2))) : SimpleGraph V where
  Adj x y := dist x y = 1
  symm := ⟨fun x y h => by rwa [dist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

theorem plane_colorable : (unitDistanceGraph Set.univ).Colorable 7 := by
  obtain ⟨c, hc⟩ := seven_suffice
  let e := Complex.orthonormalBasisOneI.repr
  refine ⟨SimpleGraph.Coloring.mk (fun x => (c (e.symm x.1) : Fin 7)) fun {x y} h => hc _ _ ?_⟩
  have h' : dist x.1 y.1 = 1 := h
  rw [← dist_eq_norm, e.symm.dist_map]; exact h'

/-- **The chromatic number of the plane is at most seven.** -/
theorem plane_le_seven : (unitDistanceGraph Set.univ).chromaticNumber ≤ 7 := plane_colorable.chromaticNumber_le

/-- The statement of OpenAI's `Erdos508.HadwigerNelsonProblem` (2026-12-09): **the chromatic number of the plane is seven.** -/
def HadwigerNelson : Prop := (unitDistanceGraph Set.univ).chromaticNumber = 7

/-- Six colours fail. -/
theorem six_fail (h : HadwigerNelson) : ¬ (unitDistanceGraph Set.univ).Colorable 6 := fun h6 => by
  have := h6.chromaticNumber_le
  rw [h] at this
  exact absurd this (by decide)

/-- **Every colouring of the plane with seven colours uses all seven**: no point of the Fano plane can be left out. -/
theorem all_seven_used (h : HadwigerNelson) (c : (unitDistanceGraph Set.univ).Coloring (Fin 7)) : Function.Surjective c := by
  intro i
  by_contra! hi
  refine six_fail h ?_
  have hc : (unitDistanceGraph Set.univ).Coloring {j : Fin 7 // j ≠ i} :=
    SimpleGraph.Coloring.mk (fun x => ⟨c x, hi x⟩) fun hxy he => c.valid hxy (congrArg Subtype.val he)
  have := hc.colorable
  simpa using this

end RH.PlaneSeven
