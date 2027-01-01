import Vendor.Whole.Jan01.PlaneSeven.FrobeniusShtuka
import Vendor.Whole.Dec28.SqrtNegSeven.SqrtNegSeven
import Vendor.Whole.Dec28.FrobeniusCount.Joins

/-!
# The loop is the Frobenius at 2

Tom, 2027-01-01: "prove the loop is the Frobenius at 2".

The loop of cell 12 is `λ = (−1, 1, 0, 0)`, with `λ² − λ + 2 = 0`; its reverse is `λ̄ = 1 − λ = (0, −1, 0, 0)`. The curve of the cell is the `−7` curve `cm7`,
`y² = x³ − 35x − 98`, whose good model at 2 is Cremona's 49a1, `E49 : y² + xy = x³ − x² − 2x − 1`, with `Δ = −343`.

**Used by name.** `RH.OggShtuka.exists_cm7_omega` (over every algebraically closed field with `2 ≠ 0`, `cm7` has a rational endomorphism `ω` with `ω² − ω + 2 = 0`: complex
multiplication by `(1 + √−7)/2`), `RH.FrobeniusCount.frobenius_charPoly_ap` (over `𝔽_p`, Frobenius satisfies `π² − a_p π + p = 0` with `a_p = p + 1 − #E(𝔽_p)`, no hypothesis),
`RH.PlaneSeven.emb_square`, `mem_shell_iff`, `cell_twelve_is_cm7`.

**Proved here.**
* **`roots_are_loops`**: in the lattice of cell 12 the only roots of `X² − X + 2` are the loop and its reverse. An element `q` of trace `t` and norm `n` has `q² − tq + n = 0`; with
  `q² − q + 2 = 0` this gives `(1 − t) q = 2 − n`, so either `q` is a rational number, which `X² − X + 2` does not allow, or `t = 1` and `n = 2`: a loop of trace 1.
* **`omega_is_loop`**: in characteristic 167, for every map of rings `θ` of the endomorphism ring of `cm7` onto the lattice of cell 12, the complex multiplication `ω` goes to the
  loop `λ` or to its reverse `λ̄`. `θ` need not be injective. **`omega_is_loop'`**: such a `θ` exists.
* **`frobenius_two`**: in characteristic 2, on 49a1, the Frobenius `(x, y) ↦ (x², y²)` satisfies `π² − π + 2 = 0`, the loop's equation. The input is `#E49(𝔽₂) = 2`
  (**`E49_two_card`**: the points are `O` and `(0, 1)`), so `a₂ = 1` (**`E49_two_trace`**).
* **`E49_is_cm7`**: over `ℚ`, the change of variables `(u, r, s, t) = (1/2, 1/4, −1/2, −1/8)` carries 49a1 to `cm7`; **`E49_j`**: `j = −3375`, and **`E49_Δ`**: `Δ = −343`, a unit at 2.
* **`loop_is_frobenius_at_two`**: the three together.

**What is proved and what is read.** At 167 the loop is the image of the complex multiplication `ω` of the curve, up to its conjugate (proved). At 2 the curve's Frobenius satisfies
the same equation `X² − X + 2 = 0` (proved). That `ω` reduced modulo a prime over 2 is the Frobenius, with `2 = λ λ̄`
split in `ℚ(√−7)`, is proved next (`ReductionTwo.reduction_is_frobenius`: `ω`'s formula on 49a1 has coefficients in `ℤ[α]`, and at the prime `(2, α)` it is `(x², y²)`). The two roots `λ`, `λ̄` are the Frobenius at the two primes over 2, and the map `θ` cannot tell them apart, as `frobenius_reverses_loop`
swaps them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra RH.LevelTheta WeierstrassCurve
open scoped Quaternion

/-- The loop reversed: `λ̄ = 1 − λ`. -/
def lamBar : Fin 4 → ℤ := ![0, -1, 0, 0]

theorem lamBar_conj : emb lamBar = star (emb lamv) ∧ emb lamv + emb lamBar = 1 ∧ emb lamv * emb lamBar = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [emb, lamv, lamBar] <;> norm_num

theorem loop_root : emb lamv * emb lamv + 2 = emb lamv ∧ emb lamBar * emb lamBar + 2 = emb lamBar := by
  constructor <;> ext <;> simp [emb, lamv, lamBar] <;> norm_num

set_option maxRecDepth 100000 in
/-- The two loops of trace 1. -/
theorem shell_trace_one : ∀ x ∈ shell 12 2, trv 12 ⬝ᵥ x = 1 → x = lamv ∨ x = lamBar := by decide +kernel

/-- **The roots of `X² − X + 2` in the lattice of cell 12 are the loop and its reverse.** -/
theorem roots_are_loops (x : Fin 4 → ℤ) (h : emb x * emb x + 2 = emb x) : x = lamv ∨ x = lamBar := by
  have hs := emb_square x
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((trv 12 ⬝ᵥ x : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = ((qfZ 12 x : ℤ) : ℚ) / 2 := ⟨_, rfl⟩
  rw [← ht, ← hn] at hs
  have key : ((1 - t : ℚ) : ℍ[ℚ, -7, -167]) * emb x = ((2 - n : ℚ) : ℍ[ℚ, -7, -167]) := by
    have e : ((1 - t : ℚ) : ℍ[ℚ, -7, -167]) * emb x - ((2 - n : ℚ) : ℍ[ℚ, -7, -167]) =
        (emb x * emb x - (t : ℍ[ℚ, -7, -167]) * emb x + (n : ℍ[ℚ, -7, -167])) - (emb x * emb x + 2 - emb x) := by
      push_cast; noncomm_ring
    rw [hs, h] at e
    simp only [sub_self] at e
    exact sub_eq_zero.1 e
  have ht1 : t = 1 := by
    by_contra hne
    have hne' : (1 - t : ℚ) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hqr : emb x = (((1 - t)⁻¹ * (2 - n) : ℚ) : ℍ[ℚ, -7, -167]) := by
      rw [QuaternionAlgebra.coe_mul, ← key, ← mul_assoc, ← QuaternionAlgebra.coe_mul, inv_mul_cancel₀ hne',
        QuaternionAlgebra.coe_one, one_mul]
    generalize ((1 - t)⁻¹ * (2 - n) : ℚ) = r at hqr
    rw [hqr] at h
    have hre := congrArg QuaternionAlgebra.re h
    simp at hre
    nlinarith [sq_nonneg (r - 1 / 2)]
  have hti : trv 12 ⬝ᵥ x = 1 := by
    have : ((trv 12 ⬝ᵥ x : ℤ) : ℚ) = 1 := ht ▸ ht1
    exact_mod_cast this
  have hn2 : n = 2 := by
    rw [ht1, sub_self, QuaternionAlgebra.coe_zero, zero_mul] at key
    have := congrArg QuaternionAlgebra.re key
    simp at this
    linarith
  have hqf : qfZ 12 x = 4 := by
    have : ((qfZ 12 x : ℤ) : ℚ) = 4 := by rw [hn] at hn2; linarith
    exact_mod_cast this
  exact shell_trace_one x ((mem_shell_iff 12 2 (by norm_num) x).2 (by omega)) hti

/-! ## At 167: the complex multiplication is the loop -/

section at167

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [Fact (Nat.Prime 167)] [CharP κ 167]

/-- **The complex multiplication of `cm7` goes to the loop or its reverse** under every map of rings onto the lattice of cell 12. -/
theorem omega_is_loop (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)) →+* ℍ[ℚ, -7, -167])
    (hr : Set.range θ = (O12 : Set ℍ[ℚ, -7, -167])) :
    ∃ ω : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)), ω * ω + 2 = ω ∧ (θ ω = emb lamv ∨ θ ω = emb lamBar) := by
  have h2 : (2 : κ) ≠ 0 := RH.OggShtuka.two_ne_zero_of_charP (p := 167) (by norm_num)
  obtain ⟨ω, hωr, hω⟩ := RH.OggShtuka.exists_cm7_omega (κ := κ) h2
  let ωE : AddMonoid.End ((RH.OggShtuka.cm7 κ).baseChange κ).toAffine.Point := ω
  have hωE : ωE ∈ rationalEndSubring κ (RH.OggShtuka.cm7 κ) :=
    (mem_rationalEndSubring_iff_mem_rationalHomSet κ (RH.OggShtuka.cm7 κ) ωE).2 hωr
  have hrel : (⟨ωE, hωE⟩ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ))) * ⟨ωE, hωE⟩ + 2 = ⟨ωE, hωE⟩ := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro P
    exact hω P
  refine ⟨⟨ωE, hωE⟩, hrel, ?_⟩
  have hθ := congrArg θ hrel
  rw [map_add, map_mul, map_ofNat] at hθ
  have hm : θ ⟨ωE, hωE⟩ ∈ O12 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := mem_O12.1 hm
  rw [← hx] at hθ ⊢
  rcases roots_are_loops x hθ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The same with the map of `cell_twelve_is_cm7`. -/
theorem omega_is_loop' [Algebra (ZMod 167) κ] [Algebra.IsAlgebraic (ZMod 167) κ] :
    ∃ θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)) →+* ℍ[ℚ, -7, -167],
      Function.Injective θ ∧ Set.range θ = (O12 : Set ℍ[ℚ, -7, -167]) ∧
      ∃ ω : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)), ω * ω + 2 = ω ∧ (θ ω = emb lamv ∨ θ ω = emb lamBar) := by
  obtain ⟨-, θ, -, hθ, hr⟩ := cell_twelve_is_cm7 (κ := κ)
  exact ⟨θ, hθ, hr, omega_is_loop θ hr⟩

end at167

/-! ## The good model at 2 -/

/-- Cremona's 49a1, `y² + xy = x³ − x² − 2x − 1`: the `−7` curve, good at 2. -/
def E49 (R : Type) [CommRing R] : WeierstrassCurve R := ⟨1, -1, 0, -2, -1⟩

theorem E49_Δ (R : Type) [CommRing R] : (E49 R).Δ = -343 := by
  simp only [E49, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The change of variables `(1/2, 1/4, −1/2, −1/8)`. -/
def toCm7 : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 1 / 4, -1 / 2, -1 / 8⟩

/-- **49a1 is `cm7`** over `ℚ`. -/
theorem E49_is_cm7 : toCm7 • E49 ℚ = RH.OggShtuka.cm7 ℚ := by
  ext <;> simp [toCm7, E49, RH.OggShtuka.cm7, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆] <;> norm_num

instance E49_elliptic : (E49 ℚ).IsElliptic := ⟨by rw [E49_Δ]; exact isUnit_iff_ne_zero.2 (by norm_num)⟩

theorem E49_j : (E49 ℚ).j = -3375 := by
  have hc : (E49 ℚ).c₄ = 105 := by
    simp only [E49, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    norm_num
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', E49_Δ, hc]
  norm_num

/-! ## At 2: the Frobenius satisfies the loop's equation -/

instance E49_two_elliptic : (E49 (ZMod 2)).IsElliptic := ⟨by rw [E49_Δ]; exact isUnit_iff_ne_zero.2 (by decide)⟩

/-- The affine points of 49a1 over `𝔽₂`: only `(0, 1)`. -/
theorem E49_two_points : ∀ x y : ZMod 2, y ^ 2 + (E49 (ZMod 2)).a₁ * x * y + (E49 (ZMod 2)).a₃ * y =
    x ^ 3 + (E49 (ZMod 2)).a₂ * x ^ 2 + (E49 (ZMod 2)).a₄ * x + (E49 (ZMod 2)).a₆ ↔ x = 0 ∧ y = 1 := by
  decide

/-- **`#E49(𝔽₂) = 2`**: the point at infinity and `(0, 1)`. -/
theorem E49_two_card : (E49 (ZMod 2)).card = 2 := by
  have hP : (E49 (ZMod 2)).toAffine.Nonsingular 0 1 :=
    (E49 (ZMod 2)).toAffine.equation_iff_nonsingular.1 (((E49 (ZMod 2)).toAffine.equation_iff 0 1).2 ((E49_two_points 0 1).2 ⟨rfl, rfl⟩))
  rw [WeierstrassCurve.card, Nat.card_eq_two_iff]
  refine ⟨0, .some 0 1 hP, by simp, ?_⟩
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases P with _ | ⟨x, y, h⟩
  · left; rfl
  · right
    obtain ⟨rfl, rfl⟩ := (E49_two_points x y).1 (((E49 (ZMod 2)).toAffine.equation_iff x y).1 h.1)
    rfl

/-- **`a₂ = 1`.** -/
theorem E49_two_trace : (E49 (ZMod 2)).traceOfFrobenius = 1 := by
  rw [WeierstrassCurve.traceOfFrobenius, E49_two_card, Nat.card_zmod]
  norm_num

section at2

variable {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod 2) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod 2) k]

/-- **The Frobenius at 2 satisfies the loop's equation** `π² − π + 2 = 0`, on the points of 49a1 over an algebraic closure of `𝔽₂`. -/
theorem frobenius_two :
    WeilPos.frobeniusPoint k (E49 (ZMod 2)) * WeilPos.frobeniusPoint k (E49 (ZMod 2)) + 2 = WeilPos.frobeniusPoint k (E49 (ZMod 2)) := by
  have h := RH.FrobeniusCount.frobenius_charPoly_ap (k := k) (E49 (ZMod 2))
  rw [E49_two_trace] at h
  rw [← sub_eq_zero, ← h]
  push_cast
  abel

end at2

/-- **The loop is the Frobenius at 2**, in the three parts that are proved: at 167 the complex multiplication of the cell's curve goes to the loop or its reverse; the curve is 49a1,
good at 2, with `j = −3375`; at 2 the Frobenius of 49a1 satisfies the loop's equation `X² − X + 2 = 0`, as `#E49(𝔽₂) = 2`. -/
theorem loop_is_frobenius_at_two :
    (emb lamv * emb lamv + 2 = emb lamv ∧ emb lamv + emb lamBar = 1 ∧ emb lamv * emb lamBar = 2) ∧
    (∀ (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [Fact (Nat.Prime 167)] [CharP κ 167]
      (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)) →+* ℍ[ℚ, -7, -167]), Set.range θ = (O12 : Set ℍ[ℚ, -7, -167]) →
      ∃ ω : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)), ω * ω + 2 = ω ∧ (θ ω = emb lamv ∨ θ ω = emb lamBar)) ∧
    (toCm7 • E49 ℚ = RH.OggShtuka.cm7 ℚ ∧ (E49 ℚ).j = -3375 ∧ (E49 ℚ).Δ = -343) ∧
    ((E49 (ZMod 2)).traceOfFrobenius = 1 ∧
      ∀ (k : Type) [Field k] [DecidableEq k] [Algebra (ZMod 2) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod 2) k],
        WeilPos.frobeniusPoint k (E49 (ZMod 2)) * WeilPos.frobeniusPoint k (E49 (ZMod 2)) + 2 = WeilPos.frobeniusPoint k (E49 (ZMod 2))) :=
  ⟨⟨loop_root.1, lamBar_conj.2.1, lamBar_conj.2.2⟩, fun _ _ _ _ _ _ θ hr => omega_is_loop θ hr,
    ⟨E49_is_cm7, E49_j, E49_Δ ℚ⟩, ⟨E49_two_trace, fun _ _ _ _ _ _ => frobenius_two⟩⟩

end RH.PlaneSeven
