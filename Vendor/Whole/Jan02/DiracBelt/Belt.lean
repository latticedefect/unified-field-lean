import Vendor.Whole.Jan02.DiracBelt.Cover
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dirac's belt: one full turn cannot be undone, and two can

Tom, 2027-01-02: "is this just the dirac belt trick everywehren", "Write the belt". His document (`docs/DERIVATION_CHAIN_CLEAN.md` §3.0.7): "Rotate 360° → tethers are TWISTED (cannot be undone). Rotate 720° → double-twist CAN be undone".

A belt whose one end is held and whose other end is turned is a path of turns of space: at each place along it, how far it is turned. `turns n` is the belt with `n` full turns in it, about one axis. To undo it is to move it, both ends held, into the belt without a turn.

* **`belt_iff`**: `n` full turns can be undone exactly if `n` is even.
* **The trick**, `twice_undone`: a double turn is the same turn done twice, one on top of the other. Carry the second one over by a half-turn about another axis. That reverses it (`half_turn_reverses`), and the two cancel. This is done in space; no spinor is used.
* **Why one turn cannot**, `lift_end`: the spin matrix that follows `n` turns ends at `(−1)^n`, and no motion with the ends held changes where it ends.
* **`strings_iff`**: a ball with any number of strings from its surface to a wall. Turned `n` times, the strings can be made straight again, with the ball and the wall at rest and the space between moving in round shells, exactly if `n` is even; and on the way no two strings
  touch (`strings_never_touch`).

**What it teaches.** The sign of a spinor is the only thing in the way. And what undoes the double turn is the half-turn that the flip of the racket and the electron's two passes are made of.

**What it is not.** In `strings_iff` every shell moves as one piece. That strings which move freely, each on its own, cannot be freed after an odd number of turns is true and is a statement about braids of a sphere; it is not here. Nothing says that the electron has strings.

**Triviality check.** Classical (Dirac; Newman 1942). Mathlib has the lifting of paths and not this. It was not in the tree: `RH.NightQuantum.BraidSpinor` says of itself that it has nothing about belts.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracBelt

open Matrix Real
open scoped unitInterval

/-! ## 1. Turns about two axes -/

/-- The spin matrix of a turn by `θ` about the third axis. -/
def spinZ (θ : ℝ) : SU2 := suOf (cos (θ / 2)) (sin (θ / 2)) 0 0 (by nlinarith [sin_sq_add_cos_sq (θ / 2)])

/-- The spin matrix of a turn by `θ` about the second axis. -/
def spinY (θ : ℝ) : SU2 := suOf (cos (θ / 2)) 0 (-sin (θ / 2)) 0 (by nlinarith [sin_sq_add_cos_sq (θ / 2)])

theorem spinZ_add (s t : ℝ) : spinZ (s + t) = spinZ s * spinZ t := by
  have e : (s + t) / 2 = s / 2 + t / 2 := by ring
  refine su2_ext ?_ ?_ ?_ ?_ <;> show _ = ((spinZ s).1 * (spinZ t).1) _ _ <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
    (apply Complex.ext <;> simp [spinZ, suOf, e, cos_add, sin_add] <;> ring)

theorem spinZ_zero : spinZ 0 = 1 := by
  refine su2_ext ?_ ?_ ?_ ?_ <;> apply Complex.ext <;> simp [spinZ, suOf]

theorem spinZ_neg (t : ℝ) : spinZ (-t) = (spinZ t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← spinZ_add, neg_add_cancel, spinZ_zero]

theorem spinZ_full : spinZ (2 * π) = minus := by
  have e : 2 * π / 2 = π := by ring
  refine su2_ext ?_ ?_ ?_ ?_ <;> apply Complex.ext <;> simp [spinZ, minus, suOf, e]

/-- **The half-turn about the second axis reverses every turn about the third.** -/
theorem half_turn_reverses (t : ℝ) : spinY π * spinZ t * (spinY π)⁻¹ = (spinZ t)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, ← spinZ_neg]
  have e : -t / 2 = -(t / 2) := by ring
  refine su2_ext ?_ ?_ ?_ ?_ <;> show ((spinY π).1 * (spinZ t).1) _ _ = ((spinZ (-t)).1 * (spinY π).1) _ _ <;>
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] <;> apply Complex.ext <;> simp [spinZ, spinY, suOf, e]

theorem spinY_zero : spinY 0 = 1 := by
  refine su2_ext ?_ ?_ ?_ ?_ <;> apply Complex.ext <;> simp [spinY, suOf]

theorem continuous_suOf {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (h : ∀ x, a x ^ 2 + b x ^ 2 + c x ^ 2 + d x ^ 2 = 1) : Continuous fun x => suOf (a x) (b x) (c x) (d x) (h x) := by
  have k : ∀ {f g : X → ℝ}, Continuous f → Continuous g → Continuous fun x => (⟨f x, g x⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  exacts [k ha hb, k hc hd, k hc.neg hd, k ha hb.neg]

theorem continuous_spinZ : Continuous spinZ := continuous_suOf (by fun_prop) (by fun_prop) continuous_const continuous_const _

theorem continuous_spinY : Continuous spinY := continuous_suOf (by fun_prop) continuous_const (by fun_prop) continuous_const _

theorem minus_sq : minus * minus = 1 := by
  apply Subtype.ext; rw [minus_mul, minus_val, neg_neg]; rfl

/-- The spin matrix after `n` full turns is `(−1)^n`. -/
theorem spinZ_turns (n : ℤ) : spinZ (2 * π * n) = minus ^ n := by
  have hn : ∀ n : ℕ, spinZ (2 * π * n) = minus ^ n := fun n => by
    induction n with
    | zero => simp [spinZ_zero]
    | succ n ih => rw [pow_succ, ← ih, ← spinZ_full, ← spinZ_add]; congr 1; push_cast; ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hn m
  · rw [_root_.zpow_neg, zpow_natCast, ← hn m, ← spinZ_neg]; congr 1; push_cast; ring

theorem minus_zpow (n : ℤ) : minus ^ n = 1 ↔ Even n := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.1 hn
    rw [zpow_add, zpow_mul, zpow_ofNat, pow_two, minus_sq, one_zpow, one_mul, zpow_one] at h
    exact minus_ne_one h
  · rintro ⟨k, rfl⟩
    rw [← two_mul, zpow_mul, zpow_ofNat, pow_two, minus_sq, one_zpow]

/-! ## 2. The belt -/

theorem cover_minus : cover minus = 1 := (cover_eq_one_iff _).2 (.inr rfl)

/-- The turn of space by `θ` about the third axis. -/
def spaceZ (θ : ℝ) : SO3 := cover (spinZ θ)

theorem spaceZ_val (θ : ℝ) : (spaceZ θ).1 = !![cos θ, -sin θ, 0; sin θ, cos θ, 0; 0, 0, 1] := by
  have e : θ = 2 * (θ / 2) := by ring
  have h := sin_sq_add_cos_sq (θ / 2)
  have c : cos θ = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 := by rw [e, cos_two_mul, ← e]; linarith
  have s : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [e, sin_two_mul, ← e]
  rw [c, s]
  show turnOf (spinZ θ).1 = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [turnOf, spinZ, suOf, rot] <;> nlinarith

theorem spaceZ_full (n : ℤ) : spaceZ (2 * π * n) = 1 := by rw [spaceZ, spinZ_turns, map_zpow, cover_minus, one_zpow]

/-- **The belt with `n` full turns in it.** -/
def turns (n : ℤ) : Path (1 : SO3) 1 where
  toFun t := spaceZ (2 * π * n * t)
  continuous_toFun := continuous_cover.comp (continuous_spinZ.comp (by fun_prop))
  source' := by simp [spaceZ, spinZ_zero]
  target' := by simpa using spaceZ_full n

theorem turns_apply (n : ℤ) (t : I) : turns n t = spaceZ (2 * π * n * t) := rfl

theorem turns_zero : turns 0 = Path.refl 1 := by
  apply Path.ext; funext t; simp [turns_apply, spaceZ, spinZ_zero]

/-- **The trick**, in any group of motions: a closed way `p` that some motion `w` carries to its reverse, if `w` can be reached from rest, is undone when it is done twice. The second one is carried over along the way to `w`. -/
theorem twice_undone {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {w : G} (R : Path (1 : G) w) (p q : Path (1 : G) 1) (hq : ∀ t, q t = p t * p t)
    (h : ∀ t, w * p t * w⁻¹ = (p t)⁻¹) : q.Homotopic (Path.refl 1) :=
  ⟨{ toFun := fun x => p x.2 * (R x.1 * p x.2 * (R x.1)⁻¹)
     continuous_toFun := by fun_prop
     map_zero_left := fun t => by simp [hq]
     map_one_left := fun t => by simp [h]
     prop' := fun s t ht => by
      rcases ht with rfl | ht
      · simp
      · rw [Set.mem_singleton_iff] at ht; subst ht; simp }⟩

/-- **An even number of full turns can be undone.** -/
theorem even_undone {n : ℤ} (hn : Even n) : (turns n).Homotopic (Path.refl 1) := by
  obtain ⟨k, rfl⟩ := hn
  refine twice_undone (w := cover (spinY π)) ⟨⟨fun t => cover (spinY (π * t)), continuous_cover.comp (continuous_spinY.comp (by fun_prop))⟩, by simp [spinY_zero], by simp⟩ (turns k) _ (fun t => ?_) fun t => ?_
  · rw [turns_apply, turns_apply, spaceZ, spaceZ, ← map_mul, ← spinZ_add]; congr 2; push_cast; ring
  · rw [turns_apply, spaceZ, ← map_inv, ← map_mul, ← map_mul, half_turn_reverses, map_inv]

/-- The spin matrices that follow the belt, from `1`. -/
def follow (n : ℤ) : C(I, SU2) := ⟨fun t => spinZ (2 * π * n * t), continuous_spinZ.comp (by fun_prop)⟩

/-- **The spin matrix that follows `n` turns ends at `(−1)^n`.** -/
theorem lift_end (n : ℤ) : cover_is_covering.isCoveringMap.liftPath (turns n) 1 (by simp) 1 = minus ^ n := by
  have h : follow n = cover_is_covering.isCoveringMap.liftPath (turns n) 1 (by simp) :=
    (cover_is_covering.isCoveringMap.eq_liftPath_iff' _).2 ⟨rfl, by simp [follow, spinZ_zero]⟩
  rw [← h, ← spinZ_turns]; simp [follow]

/-- **Dirac's belt**: `n` full turns can be undone, with the ends held, exactly if `n` is even. -/
theorem belt_iff (n : ℤ) : (turns n).Homotopic (Path.refl 1) ↔ Even n := by
  refine ⟨fun h => ?_, even_undone⟩
  rw [← turns_zero] at h
  have e : cover_is_covering.isCoveringMap.liftPath (turns n) 1 (by simp) 1 = cover_is_covering.isCoveringMap.liftPath (turns 0) 1 (by simp) 1 :=
    cover_is_covering.isCoveringMap.liftPath_apply_one_eq_of_homotopicRel h 1 (by simp) (by simp)
  rw [lift_end, lift_end, zpow_zero] at e
  exact (minus_zpow n).1 e

/-- One full turn cannot be undone, and two can. -/
theorem one_held_two_free : ¬ (turns 1).Homotopic (Path.refl 1) ∧ (turns 2).Homotopic (Path.refl 1) :=
  ⟨fun h => by simpa using (belt_iff 1).1 h, (belt_iff 2).2 (by decide)⟩

/-! ## 3. Strings -/

/-- The place at the depth `r` on the string that starts at the point `u` of the ball, when the shells are turned by `F`. The ball has the radius 1 and the wall the radius 2. -/
def string (F : I → SO3) (r : I) (u : Fin 3 → ℝ) : Fin 3 → ℝ := (1 + (r : ℝ)) • ((F r).1 *ᵥ u)

theorem turn_length (A : SO3) (u : Fin 3 → ℝ) : (A.1 *ᵥ u) ⬝ᵥ (A.1 *ᵥ u) = u ⬝ᵥ u := by
  have h : A.1ᵀ * A.1 = 1 := mul_eq_one_comm.1 ((Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]

/-- **No two strings touch**, and no string touches itself, however the shells are turned. -/
theorem strings_never_touch (F : I → SO3) {r r' : I} {u u' : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hu' : u' ⬝ᵥ u' = 1) (h : string F r u = string F r' u') : r = r' ∧ u = u' := by
  have l : ∀ (r : I) (u : Fin 3 → ℝ), u ⬝ᵥ u = 1 → string F r u ⬝ᵥ string F r u = (1 + (r : ℝ)) ^ 2 := fun r u hu => by
    rw [string, smul_dotProduct, dotProduct_smul, turn_length, hu]; simp [pow_two]
  have e : (1 + (r : ℝ)) ^ 2 = (1 + (r' : ℝ)) ^ 2 := by rw [← l r u hu, h, l r' u' hu']
  have hr : r = r' := Subtype.ext (by have := r.2.1; have := r'.2.1; nlinarith)
  subst hr
  refine ⟨rfl, ?_⟩
  have h1 : (F r).1 *ᵥ u = (F r).1 *ᵥ u' := smul_right_injective _ (by have := r.2.1; positivity : (1 + (r : ℝ)) ≠ 0) h
  have hA : (F r).1ᵀ * (F r).1 = 1 := mul_eq_one_comm.1 ((Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (F r).2).1)
  simpa [hA] using congrArg ((F r).1ᵀ *ᵥ ·) h1

/-- **A ball on strings, turned `n` times.** The strings can be made straight, with the ball and the wall at rest and the shells between them turning, exactly if `n` is even. -/
theorem strings_iff (n : ℤ) : (∃ F : C(I × I, SO3), (∀ r u, string (fun r => F (0, r)) r u = string (turns n) r u) ∧ (∀ r u, string (fun r => F (1, r)) r u = (1 + (r : ℝ)) • u) ∧
      ∀ s, F (s, 0) = 1 ∧ F (s, 1) = 1) ↔ Even n := by
  have cancel : ∀ (r : I) (A B : SO3), (∀ u, (1 + (r : ℝ)) • (A.1 *ᵥ u) = (1 + (r : ℝ)) • (B.1 *ᵥ u)) → A = B := fun r A B h =>
    Subtype.ext (Matrix.mulVec_injective (funext fun u => smul_right_injective _ (by have := r.2.1; positivity : (1 + (r : ℝ)) ≠ 0) (h u)))
  rw [← belt_iff]
  constructor
  · rintro ⟨F, h0, h1, he⟩
    exact ⟨{ toFun := F
             continuous_toFun := F.continuous
             map_zero_left := fun r => cancel r _ _ (h0 r)
             map_one_left := fun r => cancel r _ 1 fun u => by simpa [string] using h1 r u
             prop' := fun s r hr => by
              rcases hr with rfl | hr
              · simp [(he s).1]
              · rw [Set.mem_singleton_iff] at hr; subst hr; simp [(he s).2] }⟩
  · rintro ⟨H⟩
    exact ⟨H.toContinuousMap, fun r u => by simp [string], fun r u => by simp [string], fun s => ⟨by simp, by simp⟩⟩

end RH.DiracBelt

#print axioms RH.DiracBelt.half_turn_reverses
#print axioms RH.DiracBelt.twice_undone
#print axioms RH.DiracBelt.lift_end
#print axioms RH.DiracBelt.belt_iff
#print axioms RH.DiracBelt.strings_never_touch
#print axioms RH.DiracBelt.strings_iff
