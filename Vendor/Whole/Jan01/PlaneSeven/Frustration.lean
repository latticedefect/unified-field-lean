import Vendor.Whole.Jan01.PlaneSeven.Joins
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec28.SqrtNegSeven.SqrtNegSeven

/-!
# The 7 of `144 − 7` and the seven colours: one polynomial, and the loop of the `−7` curve turns a corner

Tom, 2027-01-01: "should be stress frustration 144-7". In chapter 6 the integer `137` is `N_{B₆} − b`, with `b = |r² − 4·2| = 7`, where `r = −1` is the trace
of the golden pair of `B₂(167)` (`RH.AlphaDigits.bFrust`, `rGolden`). So `−b` is the discriminant of `μ² − rμ + 2 = μ² + μ + 2` (§6.2.3; the golden Frobenius
of receipt 87).

**Proved here.**
* `golden_is_corner`: the roots of that polynomial are the two corner waves of the seven-colouring: a wave on the seven colours added over the squares, and
  the same wave added over the nonsquares.
* `frustration_is_hands`, **`backbone`**: the difference of the two waves has the square `−b`, so `144 + (difference)² = 137`, and `b` is the number of
  colours. The difference is Gauss's sum for the quadratic character modulo 7, whose square is `−7` because there are seven colours.
* **`loop_turns_corner`**: the curve `cm7` with multiplication by `ℤ[(1 + √−7)/2]` has a point `Q` of order 7 on whose seven multiples its endomorphism `ω` of
  degree 2, `ω² + 2 = ω`, acts as multiplication by 4. Number the multiples by the colours: `ω` takes `1 → 4 → 2 → 1`, so it goes round one corner, and the three
  points of a corner add up to zero (`corner_sum`).

**Triviality.** `golden_is_corner` holds because both polynomials have trace `−1` and norm `2`: in the network the trace is the golden pair's and `2` is the step's
prime; on the colours the trace is minus the colour `0` and `2` is `3 − 1`, three colours at a corner less the one that two corners share. Two small integers agree
on each side. `loop_turns_corner` is a map between `ω` and the colours; it is the reduction of `ℤ[ω]` modulo `√−7`.

**Next.** `Loop.lean` and `Maximal.lean`: the two loops of the network's cell 12 are the golden Frobenius (receipt 87, now in Lean).

**Not here.** A map from the golden plane of `B₂(167)` to the colours. That `137` is the strength of light is the chapter's reading; so is the word frustration.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open RH.AlphaDigits RH.OggShtuka RH.KleinCount WeierstrassCurve

section waves

variable {κ : Type} [Field κ] {z : κ}

/-- The wave `z` added over the three colours of a corner of the first hand. -/
def wave (z : κ) : κ := ∑ s ∈ squares 0, z ^ s.val

/-- The same for the other hand. -/
def wave' (z : κ) : κ := ∑ s ∈ nonsquares 0, z ^ s.val

theorem wave_eq (z : κ) : wave z = z + z ^ 2 + z ^ 4 := by
  rw [wave, show squares 0 = {1, 2, 4} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show (1 : ZMod 7).val = 1 from rfl, show (2 : ZMod 7).val = 2 from rfl, show (4 : ZMod 7).val = 4 from rfl]
  ring

theorem wave'_eq (z : κ) : wave' z = z ^ 3 + z ^ 5 + z ^ 6 := by
  rw [wave', show nonsquares 0 = {3, 5, 6} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show (3 : ZMod 7).val = 3 from rfl, show (5 : ZMod 7).val = 5 from rfl, show (6 : ZMod 7).val = 6 from rfl]
  ring

/-- The two waves have the golden pair's trace for their sum and the step's prime for their product. -/
theorem sum_prod (h7 : z ^ 7 = 1) (h1 : z ≠ 1) : wave z + wave' z = (rGolden : κ) ∧ wave z * wave' z = 2 := by
  have hc := cyclo_seven h7 h1
  rw [wave_eq, wave'_eq, rGolden_eq]
  push_cast
  constructor
  · linear_combination hc
  · linear_combination hc + (3 + z + z ^ 2 + z ^ 3) * h7

/-- **The golden polynomial's roots are the corner waves**: both hands solve `μ² − rμ + 2 = 0`, with `r` the trace of the golden pair of `B₂(167)`. -/
theorem golden_is_corner (h7 : z ^ 7 = 1) (h1 : z ≠ 1) :
    wave z ^ 2 - (rGolden : κ) * wave z + 2 = 0 ∧ wave' z ^ 2 - (rGolden : κ) * wave' z + 2 = 0 := by
  obtain ⟨hs, hp⟩ := sum_prod h7 h1
  constructor <;> rw [← hs, ← hp] <;> ring

/-- **The 7 is the two hands' difference, squared, with its sign**, and it is the number of colours. -/
theorem frustration_is_hands (h7 : z ^ 7 = 1) (h1 : z ≠ 1) :
    (wave z - wave' z) ^ 2 = -(bFrust : κ) ∧ bFrust = Fintype.card (ZMod 7) := by
  obtain ⟨hs, hp⟩ := sum_prod h7 h1
  have e : (wave z - wave' z) ^ 2 = (wave z + wave' z) ^ 2 - 4 * (wave z * wave' z) := by ring
  refine ⟨?_, by rw [bFrust_eq, ZMod.card]; rfl⟩
  rw [e, hs, hp, rGolden_eq, bFrust_eq]
  push_cast
  ring

/-- **`144 + (difference of the hands)² = 137`**: the chapter's backbone with the 7 read on the seven colours. -/
theorem backbone (h7 : z ^ 7 = 1) (h1 : z ≠ 1) :
    (NB6 : κ) + (wave z - wave' z) ^ 2 = ((NB6 - bFrust : ℤ) : κ) ∧ NB6 - bFrust = 137 := by
  refine ⟨?_, by rw [NB6_eq, bFrust_eq]; norm_num⟩
  rw [(frustration_is_hands h7 h1).1]
  push_cast
  ring

end waves

/-! ## The loop of degree 2 and a corner -/

/-- In a group with `ω² + 2 = ω`, a point of order 7 gives one on whose multiples `ω` is multiplication by 4. -/
theorem exists_turned {A : Type*} [AddCommGroup A] (ω : A →+ A) (hω : ∀ P, ω (ω P) + (2 : ℤ) • P = ω P) {Q₀ : A} (h0 : addOrderOf Q₀ = 7) :
    ∃ Q : A, addOrderOf Q = 7 ∧ ω Q = (4 : ℤ) • Q := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have four : ∀ Q : A, (7 : ℤ) • Q = 0 → ω Q + ω Q - Q = 0 → ω Q = (4 : ℤ) • Q := by
    intro Q h7 hk
    have h7' : (7 : ℤ) • ω Q = 0 := by rw [← map_zsmul, h7, map_zero]
    have e : ω Q = (4 : ℤ) • (ω Q + ω Q - Q) + (4 : ℤ) • Q - (7 : ℤ) • ω Q := by module
    rw [hk, h7', smul_zero, zero_add, sub_zero] at e
    exact e
  have h70 : (7 : ℤ) • Q₀ = 0 := by
    have := addOrderOf_nsmul_eq_zero Q₀
    rw [h0] at this
    exact_mod_cast this
  by_cases hk : ω Q₀ + ω Q₀ - Q₀ = 0
  · exact ⟨Q₀, h0, four Q₀ h70 hk⟩
  · have h7k : (7 : ℤ) • (ω Q₀ + ω Q₀ - Q₀) = 0 := by
      have h7' : (7 : ℤ) • ω Q₀ = 0 := by rw [← map_zsmul, h70, map_zero]
      rw [smul_sub, smul_add, h7', h70]; simp
    refine ⟨ω Q₀ + ω Q₀ - Q₀, addOrderOf_eq_prime (by exact_mod_cast h7k) hk, four _ h7k ?_⟩
    have h : ω (ω Q₀) = ω Q₀ - (2 : ℤ) • Q₀ := eq_sub_of_add_eq (hω Q₀)
    have e : ω (ω Q₀ + ω Q₀ - Q₀) + ω (ω Q₀ + ω Q₀ - Q₀) - (ω Q₀ + ω Q₀ - Q₀) = -((7 : ℤ) • Q₀) := by
      rw [map_sub, map_add, h]; module
    rw [e, h70, neg_zero]

/-- The colour `c` as a multiple of a point of order 7. -/
def at_colour {A : Type*} [AddCommGroup A] (Q : A) (c : ZMod 7) : A := c.val • Q

theorem turned_colours {A : Type*} [AddCommGroup A] {ω : A →+ A} {Q : A} (h7 : addOrderOf Q = 7) (h4 : ω Q = (4 : ℤ) • Q) (c : ZMod 7) :
    ω (at_colour Q c) = at_colour Q (4 * c) := by
  have h4' : ω Q = (4 : ℕ) • Q := by rw [h4]; exact_mod_cast rfl
  unfold at_colour
  rw [map_nsmul, h4', ← mul_nsmul, ZMod.val_mul, show (4 : ZMod 7).val = 4 from rfl]
  have h := mod_addOrderOf_nsmul Q (4 * c.val)
  rw [h7] at h
  exact h.symm

/-- **The three points of a corner add up to zero**, for the corner `{1, 2, 4}` and for its opposite. -/
theorem corner_sum {A : Type*} [AddCommGroup A] {Q : A} (h7 : addOrderOf Q = 7) :
    ∑ s ∈ squares 0, at_colour Q s = 0 ∧ ∑ s ∈ nonsquares 0, at_colour Q s = 0 := by
  have h : (7 : ℕ) • Q = 0 := h7 ▸ addOrderOf_nsmul_eq_zero Q
  constructor
  · rw [show squares 0 = {1, 2, 4} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    unfold at_colour
    rw [show (1 : ZMod 7).val = 1 from rfl, show (2 : ZMod 7).val = 2 from rfl, show (4 : ZMod 7).val = 4 from rfl, ← add_nsmul, ← add_nsmul]
    exact h
  · rw [show nonsquares 0 = {3, 5, 6} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    unfold at_colour
    rw [show (3 : ZMod 7).val = 3 from rfl, show (5 : ZMod 7).val = 5 from rfl, show (6 : ZMod 7).val = 6 from rfl, ← add_nsmul, ← add_nsmul,
      show 3 + (5 + 6) = 2 * 7 from rfl, mul_nsmul', h, nsmul_zero]

/-- **The loop of degree 2 on the `−7` curve goes round a corner.** Over every algebraically closed field in which `cm7` is elliptic and `2 ≠ 0` there are its
endomorphism `ω` with `ω² + 2 = ω` and a point `Q` of order 7 such that `ω` takes the multiple with the colour `c` to the one with the colour `4c`; from the
colour 1 it reaches the three colours `1, 4, 2` of one corner, and comes back. -/
theorem loop_turns_corner {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] (h2 : (2 : κ) ≠ 0) [(cm7 κ).IsElliptic] :
    ∃ (ω : (cm7 κ).toAffine.Point →+ (cm7 κ).toAffine.Point) (Q : (cm7 κ).toAffine.Point),
      ω ∈ WeierstrassCurve.rationalHomSet κ (cm7 κ) (cm7 κ) ∧ (∀ P, ω (ω P) + (2 : ℤ) • P = ω P) ∧ addOrderOf Q = 7 ∧
        (∀ c, ω (at_colour Q c) = at_colour Q (4 * c)) ∧
        ({1, 4, 4 * 4} : Finset (ZMod 7)) = squares 0 ∧ ω (ω (ω (at_colour Q 1))) = at_colour Q 1 := by
  obtain ⟨ω, hωr, hω⟩ := exists_cm7_omega (κ := κ) h2
  have h7 : (7 : κ) ≠ 0 := cm7_seven_ne_zero
  obtain ⟨z, hz⟩ : ∃ z : κ, z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    open Polynomial in
    have hdeg : (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : κ[X]).natDegree = 6 := by compute_degree!
    open Polynomial in
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : κ[X])
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; norm_num)))
    exact ⟨z, by simpa using hz⟩
  obtain ⟨Q₀, hQ₀⟩ := addOrderOf_seven (kernel_t hz) (kernel_y hz) h2 h7
  obtain ⟨Q, hQ, h4⟩ := exists_turned ω hω hQ₀
  have hc := turned_colours hQ h4
  exact ⟨ω, Q, hωr, hω, hQ, hc, by decide, by rw [hc, hc, hc]; congr 1⟩

end RH.PlaneSeven
