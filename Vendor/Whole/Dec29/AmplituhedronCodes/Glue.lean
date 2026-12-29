import Vendor.Whole.Dec29.AmplituhedronCodes.NullGrassmannian
import Vendor.Whole.Dec14.PrimeLadder.PrimeLadder

/-!
# Gluing two legs of a self-dual code gives a self-dual code: ABJM's projection at `q = 2`

Tom, 2026-12-29: "Prove the gluing. Gluing legs A, B of a self-dual code (x_A = x_B, delete both) gives a self-dual code, with
dimension".

In arXiv:1212.5605 an on-shell diagram is built by **amalgamation** (§4.4): direct products, and the **projection** that identifies two legs `A, B`
of a plane `C ∈ G(k + 1, n + 2)` and returns `Ĉ ∈ G(k, n)`, with minors `(a₁⋯a_k)|_Ĉ = (A a₁⋯a_k)|_C + (B a₁⋯a_k)|_C` (4.47). For ABJM (§13.2) the
projection is relative to `c_A + i c_B` (13.23), and it keeps a plane null (13.24); that is why every ABJM diagram lies in the null Grassmannian
`G(k, 2k)`. In terms of the row space, the projection keeps the vectors of `C` on which the functional `x_A + x_B` (`x_A + i x_B` for ABJM)
vanishes and deletes the two coordinates: its Plücker vector is the contraction of `C`'s with that functional, whose coefficients at
`(a₁⋯a_k)` are `(A a₁⋯a_k) ± (B a₁⋯a_k)`. Over `F₂` the three functionals `x_A + x_B`, `x_A − x_B` and `x_A + i x_B` are one, and a null plane is a
self-dual code.

* `glue C`: keep the words of `C` with `x_A = x_B` (`legSum_eq_zero_iff`) and delete the coordinates `A`, `B`, the last two.
* **`glue_selfOrth`**: if `C` is self-orthogonal so is `glue C`: deleting two equal coordinates changes a dot product by `2 x_A y_A = 0`
  (`dot_split`).
* **`two_mul_finrank_le_of_selfOrth`**: a self-orthogonal code of length `m` has dimension at most `m/2` (the tree's
  `RH.PrimeLadder.two_mul_finrank_le`, through a basis).
* **`finrank_le_inf_legs`**: cutting by one functional loses at most one dimension.
* **`finrank_glue_ge`**: deleting the legs loses at most one more, and only when the word `e_A + e_B` is in `C`; when it is, every word of `C` already
  has `x_A = x_B` (`legs_dot`), so the cut lost nothing. In both cases `dim glue C ≥ dim C − 1`.
* **`glue_selfDual`**: **gluing two legs of a self-dual code of length `n + 2` gives a self-dual code of length `n`**, of dimension
  `dim C − 1` (`finrank_glue`).
* **`golay_glue`**: the Golay code glued at its last two coordinates is a self-dual `[22, 11]` code.

**What it says.** ABJM's amalgamation, read at the prime 2, is the gluing of codes: a null plane stays a maximal null plane, `G(k + 1, 2k + 2) →
G(k, 2k)`. The dimension count is the content: one condition costs at most one dimension, the deletion at most one more, and the two losses never
both happen.

**Triviality check.** Self-orthogonality is the one-line identity `x_A y_A + x_B y_B = 0` when `x_A = x_B` and `y_A = y_B`. The theorem is the
dimension: without it `glue C` could be any self-orthogonal code, `0` included.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronCodes

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder Module

/-! ## 1. Self-orthogonal and self-dual codes -/

/-- Every two words are orthogonal. -/
def SelfOrth {m : ℕ} (S : Submodule (ZMod 2) (Fin m → ZMod 2)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ⬝ᵥ y = 0

/-- Self-orthogonal of half the length: a null plane of `F₂^m`. -/
def SelfDual {m : ℕ} (S : Submodule (ZMod 2) (Fin m → ZMod 2)) : Prop := SelfOrth S ∧ 2 * finrank (ZMod 2) S = m

/-- **A self-orthogonal code has at most half the length in dimension.** -/
theorem two_mul_finrank_le_of_selfOrth {m : ℕ} (S : Submodule (ZMod 2) (Fin m → ZMod 2)) (h : SelfOrth S) :
    2 * finrank (ZMod 2) S ≤ m := by
  set b := Module.finBasis (ZMod 2) S
  set gen : Matrix (Fin (finrank (ZMod 2) S)) (Fin m) (ZMod 2) := Matrix.of fun i => (b i : Fin m → ZMod 2) with hgen
  have hvec : ∀ v : Fin (finrank (ZMod 2) S) → ZMod 2, v ᵥ* gen = ∑ i, v i • (b i : Fin m → ZMod 2) := by
    intro v
    funext j
    simp [vecMul, dotProduct, hgen, Finset.sum_apply]
  have hrow : rowCode gen = S := by
    apply le_antisymm
    · rintro w ⟨v, rfl⟩
      rw [Matrix.vecMulLinear_apply, hvec]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
    · intro x hx
      refine ⟨b.repr ⟨x, hx⟩, ?_⟩
      rw [Matrix.vecMulLinear_apply, hvec]
      have h1 := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
      exact h1
  have horth : gen * genᵀ = 0 := by
    ext i j
    simp only [mul_apply, transpose_apply, hgen, of_apply, Matrix.zero_apply]
    exact h _ (b i).2 _ (b j).2
  have := RH.PrimeLadder.two_mul_finrank_le gen horth
  rwa [hrow] at this

/-! ## 2. The two legs -/

variable {n : ℕ}

/-- The leg `A`, coordinate `n`. -/
def legA (n : ℕ) : Fin (n + 2) := Fin.natAdd n 0

/-- The leg `B`, coordinate `n + 1`. -/
def legB (n : ℕ) : Fin (n + 2) := Fin.natAdd n 1

/-- Deleting the two legs. -/
def drop (n : ℕ) : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castAdd 2)

/-- `x ↦ x_A + x_B`. -/
def legSum (n : ℕ) : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (n + 2) => ZMod 2) (legA n) +
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin (n + 2) => ZMod 2) (legB n)

/-- **Gluing the legs `A`, `B`**: keep the words with `x_A = x_B`, delete both coordinates. -/
def glue (C : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  (C ⊓ LinearMap.ker (legSum n)).map (drop n)

theorem sum_split (g : Fin (n + 2) → ZMod 2) :
    ∑ j, g j = ∑ i : Fin n, g (Fin.castAdd 2 i) + g (legA n) + g (legB n) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_two, add_assoc]
  rfl

/-- Deleting the legs changes a dot product by `x_A y_A + x_B y_B`. -/
theorem dot_split (x y : Fin (n + 2) → ZMod 2) :
    x ⬝ᵥ y = drop n x ⬝ᵥ drop n y + x (legA n) * y (legA n) + x (legB n) * y (legB n) := by
  unfold dotProduct
  rw [sum_split]
  rfl

theorem z2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b
  decide

theorem legSum_apply (x : Fin (n + 2) → ZMod 2) : legSum n x = x (legA n) + x (legB n) := rfl

theorem legSum_eq_zero_iff (x : Fin (n + 2) → ZMod 2) : legSum n x = 0 ↔ x (legA n) = x (legB n) := by
  rw [legSum_apply, z2_add_eq_zero_iff]

/-- **Gluing keeps a code self-orthogonal.** -/
theorem glue_selfOrth {C : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)} (hC : SelfOrth C) : SelfOrth (glue C) := by
  rintro _ ⟨x, ⟨hxC, hxk⟩, rfl⟩ _ ⟨y, ⟨hyC, hyk⟩, rfl⟩
  have hx := (legSum_eq_zero_iff x).1 (LinearMap.mem_ker.1 hxk)
  have hy := (legSum_eq_zero_iff y).1 (LinearMap.mem_ker.1 hyk)
  have h := hC x hxC y hyC
  rw [dot_split, hx, hy, add_assoc, z2_add_self, add_zero] at h
  exact h

/-! ## 3. The dimension -/

/-- The word `e_A + e_B`. -/
def legs (n : ℕ) : Fin (n + 2) → ZMod 2 := fun j => if (j : ℕ) < n then 0 else 1

theorem legs_dot (x : Fin (n + 2) → ZMod 2) : x ⬝ᵥ legs n = legSum n x := by
  unfold dotProduct
  rw [sum_split, legSum_apply]
  simp [legs, legA, legB]

/-- A word with `x_A = x_B` and nothing off the legs is a multiple of `e_A + e_B`. -/
theorem eq_smul_legs {x : Fin (n + 2) → ZMod 2} (hk : drop n x = 0) (hab : x (legA n) = x (legB n)) :
    x = x (legA n) • legs n := by
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, legs]
  by_cases hj : (j : ℕ) < n
  · rw [if_pos hj, mul_zero]
    have := congrFun hk ⟨j, hj⟩
    simpa [drop, LinearMap.funLeft_apply] using this
  · rw [if_neg hj, mul_one]
    obtain h | h : (j : ℕ) = n ∨ (j : ℕ) = n + 1 := by omega
    · congr 1
      exact Fin.ext (by simp [legA, h])
    · rw [hab]
      congr 1
      exact Fin.ext (by simp [legB, h])

/-- **Cutting by `x_A = x_B` loses at most one dimension.** -/
theorem finrank_le_inf_legs (C : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)) :
    finrank (ZMod 2) C ≤ finrank (ZMod 2) ↥(C ⊓ LinearMap.ker (legSum n)) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (LinearMap.ker (legSum n))
  have h2 := LinearMap.finrank_range_add_finrank_ker (legSum n)
  have h3 : finrank (ZMod 2) (LinearMap.range (legSum n)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (legSum n))
    rwa [Module.finrank_self] at this
  have h4 := Submodule.finrank_le (C ⊔ LinearMap.ker (legSum n))
  rw [Module.finrank_fin_fun] at h2 h4
  omega

/-- **Gluing loses at most one dimension.** -/
theorem finrank_glue_ge (C : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)) (hC : SelfOrth C) :
    finrank (ZMod 2) C ≤ finrank (ZMod 2) (glue C) + 1 := by
  set D := C ⊓ LinearMap.ker (legSum n) with hD
  have hrange : LinearMap.range ((drop n).domRestrict D) = glue C := LinearMap.range_domRestrict D (drop n)
  have hker : ∀ z : D, (drop n).domRestrict D z = 0 → (z : Fin (n + 2) → ZMod 2) = (z : Fin (n + 2) → ZMod 2) (legA n) • legs n :=
    fun z hz => eq_smul_legs hz ((legSum_eq_zero_iff _).1 (LinearMap.mem_ker.1 z.2.2))
  by_cases he : legs n ∈ C
  · -- every word of `C` has `x_A = x_B`, so the cut lost nothing; the deletion loses at most the line of `e_A + e_B`
    have hCD : D = C := by
      refine inf_eq_left.2 fun x hx => LinearMap.mem_ker.2 ?_
      rw [← legs_dot]
      exact hC x hx _ he
    have heD : legs n ∈ D := hCD ▸ he
    have h1 := LinearMap.finrank_range_add_finrank_ker ((drop n).domRestrict D)
    have h2 : LinearMap.ker ((drop n).domRestrict D) ≤ Submodule.span (ZMod 2) {(⟨legs n, heD⟩ : D)} := by
      intro z hz
      rw [Submodule.mem_span_singleton]
      refine ⟨(z : Fin (n + 2) → ZMod 2) (legA n), Subtype.ext ?_⟩
      rw [Submodule.coe_smul]
      exact (hker z (LinearMap.mem_ker.1 hz)).symm
    have h3 := (Submodule.finrank_mono h2).trans (finrank_span_le_card ({(⟨legs n, heD⟩ : D)} : Set D))
    rw [Set.toFinset_singleton, Finset.card_singleton] at h3
    rw [hrange] at h1
    have h4 : finrank (ZMod 2) D = finrank (ZMod 2) C := by rw [hCD]
    omega
  · -- the deletion is injective on the cut
    have hinj : Function.Injective ((drop n).domRestrict D) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have hz' := hker z hz
      by_cases ha : (z : Fin (n + 2) → ZMod 2) (legA n) = 0
      · exact Subtype.ext (by rw [hz', ha, zero_smul]; rfl)
      · rw [(z2_ne_zero_iff _).1 ha, one_smul] at hz'
        exact absurd (hz' ▸ z.2.1) he
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [hrange] at h1
    have := finrank_le_inf_legs (n := n) C
    rw [← hD] at this
    omega

/-- **Gluing two legs of a self-dual code gives a self-dual code** (ABJM's projection (13.23)-(13.24) at `q = 2`). -/
theorem glue_selfDual {C : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)} (hC : SelfDual C) : SelfDual (glue C) := by
  refine ⟨glue_selfOrth hC.1, le_antisymm (two_mul_finrank_le_of_selfOrth _ (glue_selfOrth hC.1)) ?_⟩
  have := finrank_glue_ge C hC.1
  have := hC.2
  omega

/-- **The dimension drops by one.** -/
theorem finrank_glue {C : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)} (hC : SelfDual C) :
    finrank (ZMod 2) (glue C) + 1 = finrank (ZMod 2) C := by
  have h1 := (glue_selfDual hC).2
  have h2 := hC.2
  omega

/-! ## 4. The Golay code, glued -/

theorem golay_selfDual : SelfDual (rowCode golayGen) := by
  refine ⟨fun x hx y hy => rowCode_orth golayGen golay_orth hx hy, ?_⟩
  rw [finrank_rowCode golayGen golayR golay_R]

/-- **The Golay code glued at its last two coordinates is a self-dual `[22, 11]` code.** -/
theorem golay_glue : SelfDual (glue (n := 22) (rowCode golayGen)) ∧ finrank (ZMod 2) (glue (n := 22) (rowCode golayGen)) = 11 := by
  have h := finrank_glue (n := 22) golay_selfDual
  rw [finrank_rowCode golayGen golayR golay_R] at h
  exact ⟨glue_selfDual golay_selfDual, by omega⟩

end RH.AmplituhedronCodes

end
