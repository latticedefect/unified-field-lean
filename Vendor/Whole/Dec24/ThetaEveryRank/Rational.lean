import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.Hecke

/-!
# Even unimodular lattices of `ℚⁿ` are even unimodular lattices of `ℝⁿ`

Tom, 2026-12-25. The tree's lattices (Construction A of codes, the glued rank-32 lattices, `leechQ`) lie in `ℚⁿ` with `½ x · y`, and
self-duality is stated there against rational vectors. `realOf A` is the image in `ℝⁿ`; `evenUni_realOf`: it is
`RH.GlobalShtuka.IsEvenUnimodular`, since a real vector with rational products against a rational spanning set is rational (the
argument of `ThetaSixteen.lean` and `Theta24.lean`, for every `n`). `cnt_realOf`: same shell counts.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaEveryRank

variable {n : ℕ}

/-- `ℚⁿ → ℝⁿ`. -/
def castR (n : ℕ) : (Fin n → ℚ) →+ (Fin n → ℝ) := (Rat.castHom ℝ).toAddMonoidHom.compLeft (Fin n)

theorem castR_apply (x : Fin n → ℚ) (i : Fin n) : castR n x i = (x i : ℝ) := rfl

theorem castR_dot (x y : Fin n → ℚ) : castR n x ⬝ᵥ castR n y = ((x ⬝ᵥ y : ℚ) : ℝ) := by
  simp [dotProduct, castR_apply]

theorem castR_injective : Function.Injective (castR n) := fun x y h => funext fun i => by
  have := congrFun h i
  simpa [castR_apply] using this

/-- The image of a lattice of `ℚⁿ` in `ℝⁿ`. -/
def realOf (A : AddSubgroup (Fin n → ℚ)) : AddSubgroup (Fin n → ℝ) := A.map (castR n)

theorem mem_realOf {A : AddSubgroup (Fin n → ℚ)} {v : Fin n → ℝ} : v ∈ realOf A ↔ ∃ x ∈ A, castR n x = v :=
  AddSubgroup.mem_map

/-- `A ⊂ ℚⁿ` is even and self-dual for `½ x · y`. -/
def RatEvenUni (A : AddSubgroup (Fin n → ℚ)) : Prop :=
  (∀ x ∈ A, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) ∧ ∀ x : Fin n → ℚ, (∀ y ∈ A, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ A

variable {A : AddSubgroup (Fin n → ℚ)}

/-- `A` spans `ℚⁿ`: a rational vector orthogonal to `A` lies in `A`, so it is `0`. -/
theorem span_rat_top (hA : RatEvenUni A) : Submodule.span ℚ (A : Set (Fin n → ℚ)) = ⊤ := by
  by_contra h
  obtain ⟨f, hf0, hle⟩ :=
    (Submodule.span ℚ (A : Set (Fin n → ℚ))).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h)
  let w : Fin n → ℚ := fun i => f (Pi.single i 1)
  have hfw : ∀ y, f y = w ⬝ᵥ y := by
    intro y
    have hy : y = ∑ i, y i • (Pi.single i 1 : Fin n → ℚ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hker : ∀ y ∈ A, w ⬝ᵥ y = 0 := fun y hy => by
    have := hle (Submodule.subset_span hy)
    rw [LinearMap.mem_ker, hfw] at this
    exact this
  have hwA : w ∈ A := (hA.2 w).1 fun y hy => ⟨0, by rw [hker y hy]; simp⟩
  have hw0 : w = 0 := dotProduct_self_eq_zero.1 (hker w hwA)
  apply hf0
  refine LinearMap.ext fun y => ?_
  rw [hfw, hw0, zero_dotProduct]
  rfl

/-- A real vector with rational products against `A` is rational. -/
theorem rat_of_dot (hA : RatEvenUni A) (x : Fin n → ℝ) (hx : ∀ y ∈ A, ∃ q : ℚ, x ⬝ᵥ castR n y = q) :
    ∃ w : Fin n → ℚ, castR n w = x := by
  have key : ∀ v ∈ Submodule.span ℚ (A : Set (Fin n → ℚ)), ∃ q : ℚ, x ⬝ᵥ castR n v = q := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy => exact hx y hy
    | zero => exact ⟨0, by rw [map_zero, dotProduct_zero, Rat.cast_zero]⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, dotProduct_add, ha, hb, Rat.cast_add]⟩
    | smul c y _ hy =>
      obtain ⟨a, ha⟩ := hy
      refine ⟨c * a, ?_⟩
      have : castR n (c • y) = (c : ℝ) • castR n y := by
        funext i
        simp [castR_apply]
      rw [this, dotProduct_smul, ha, smul_eq_mul, Rat.cast_mul]
  choose w hw using fun i : Fin n => key (Pi.single i 1) (by rw [span_rat_top hA]; trivial)
  refine ⟨w, funext fun i => ?_⟩
  have h1 : castR n (Pi.single i 1) = Pi.single i (1 : ℝ) := by
    funext j
    rw [castR_apply]
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  rw [castR_apply, ← hw i, h1, dotProduct_single, mul_one]

/-- **An even unimodular lattice of `ℚⁿ` is one of `ℝⁿ`.** -/
theorem evenUni_realOf (hA : RatEvenUni A) : EvenUni (realOf A) := by
  refine ⟨?_, fun x => ⟨fun h => ?_, ?_⟩⟩
  · rintro _ hx0
    obtain ⟨x, hx, rfl⟩ := mem_realOf.1 hx0
    obtain ⟨z, hz⟩ := hA.1 x hx
    exact ⟨z, by rw [castR_dot, hz]; push_cast; ring⟩
  · obtain ⟨w, rfl⟩ := rat_of_dot hA x fun y hy => by
      obtain ⟨z, hz⟩ := h _ (mem_realOf.2 ⟨y, hy, rfl⟩)
      exact ⟨2 * z, by rw [hz]; push_cast; ring⟩
    refine mem_realOf.2 ⟨w, (hA.2 w).1 fun y hy => ?_, rfl⟩
    obtain ⟨z, hz⟩ := h _ (mem_realOf.2 ⟨y, hy, rfl⟩)
    refine ⟨z, ?_⟩
    rw [castR_dot] at hz
    exact_mod_cast hz
  · rintro hx0 _ hy0
    obtain ⟨x, hx, rfl⟩ := mem_realOf.1 hx0
    obtain ⟨y, hy, rfl⟩ := mem_realOf.1 hy0
    obtain ⟨z, hz⟩ := (hA.2 x).2 hx y hy
    exact ⟨z, by rw [castR_dot, hz]; push_cast; ring⟩

/-- The shell counts of `realOf A` are those of `A`. -/
theorem cnt_realOf (A : AddSubgroup (Fin n → ℚ)) (m : ℕ) :
    cnt (realOf A) m = {x | x ∈ A ∧ x ⬝ᵥ x = 4 * (m : ℚ)}.ncard := by
  rw [cnt, ← Set.ncard_image_of_injective _ castR_injective]
  congr 1
  ext v
  constructor
  · rintro ⟨hv, h⟩
    obtain ⟨x, hx, rfl⟩ := mem_realOf.1 hv
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [castR_dot] at h
    exact_mod_cast h
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨mem_realOf.2 ⟨x, hx, rfl⟩, ?_⟩
    rw [castR_dot, h]
    push_cast
    ring

end RH.ThetaEveryRank

#print axioms RH.ThetaEveryRank.castR_dot
#print axioms RH.ThetaEveryRank.castR_injective
#print axioms RH.ThetaEveryRank.mem_realOf
#print axioms RH.ThetaEveryRank.span_rat_top
#print axioms RH.ThetaEveryRank.rat_of_dot
#print axioms RH.ThetaEveryRank.evenUni_realOf
#print axioms RH.ThetaEveryRank.cnt_realOf
#print axioms RH.ThetaEveryRank.castR_apply
