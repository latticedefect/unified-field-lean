import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeFourier
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Clauses

/-!
# The circle cut into arcs

`J` points at the spacing `w = L/J` on the circle of length `L`.

* **`card_near_le`**: at most `2rN/L + 1` of `N` equally spaced points lie within `r` of a point of the circle.
* `piece J j h`: the test function `h` cut to the arc of radius `w` around the point number `j`, by the bumps of `FreeFourier.lean` divided by their sum. **`sum_piece`**: the pieces add up to `h`;
  `abs_piece_le`: each is at most `|h|`; `piece_supp`: each lives within `w` of its point.
* **`piece_apart`**: two pieces whose points are at least `3w` apart have supports farther apart than `w`; **`card_neighbours_le`**: every piece has at most `7` others that are nearer.

Used by name: `bump`, `bump_nonneg`, `bump_pos_iff`, `circDist_triangle`, `circDist_comm`, `circDist_le_abs` (`FreeFourier.lean`), `circDist`, `Apart` (`Clauses.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open Set RH.GravityLaw.ManyPoints

variable {L : ℝ}

/-- **Few of `N` equally spaced points lie near a point of the circle.** -/
theorem card_near_le (hL : 0 < L) {N : ℕ} (hN : 0 < N) (y : ℝ) {r : ℝ} (hr : 0 ≤ r) (s : Finset (Fin N)) (hs : ∀ i ∈ s, circDist L ((i : ℕ) * (L / N)) y ≤ r) :
    (s.card : ℝ) ≤ 2 * r * N / L + 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let φ : Fin N → ℤ := fun i => ((i : ℕ) : ℤ) - round (L⁻¹ * ((i : ℕ) * (L / N) - y)) * N
  have hφ : ∀ i : Fin N, circDist L ((i : ℕ) * (L / N)) y = |(φ i : ℝ) * (L / N) - y| := fun i => by
    rw [circDist, AddCircle.norm_eq]
    congr 1
    show _ = ((((i : ℕ) : ℤ) - round (L⁻¹ * ((i : ℕ) * (L / N) - y)) * N : ℤ) : ℝ) * (L / N) - y
    push_cast
    field_simp
    ring
  have hinj : Set.InjOn φ s := fun i _ i' _ h => by
    have h1 : ((i : ℕ) : ℤ) % N = ((i' : ℕ) : ℤ) % N := by
      have h2 : ((i : ℕ) : ℤ) = ((i' : ℕ) : ℤ) + (round (L⁻¹ * ((i : ℕ) * (L / N) - y)) - round (L⁻¹ * ((i' : ℕ) * (L / N) - y))) * N := by
        have h3 : ((i : ℕ) : ℤ) - round (L⁻¹ * ((i : ℕ) * (L / N) - y)) * N = ((i' : ℕ) : ℤ) - round (L⁻¹ * ((i' : ℕ) * (L / N) - y)) * N := h
        linarith
      rw [h2, Int.add_mul_emod_self_right]
    have a1 := Nat.mod_eq_of_lt i.2
    have a2 := Nat.mod_eq_of_lt i'.2
    refine Fin.ext ?_
    have h4 : ((i : ℕ) % N : ℕ) = (i' : ℕ) % N := by exact_mod_cast h1
    rwa [a1, a2] at h4
  have hmem : ∀ i ∈ s, φ i ∈ Finset.Icc ⌈(y - r) * N / L⌉ ⌊(y + r) * N / L⌋ := fun i hi => by
    have h1 := hs i hi
    rw [hφ, abs_le] at h1
    have e : (φ i : ℝ) = (φ i : ℝ) * (L / N) * N / L := by field_simp
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, e]
    constructor
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN'.le) hL.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN'.le) hL.le
  have hcard := Finset.card_le_card_of_injOn φ hmem hinj
  rw [Int.card_Icc] at hcard
  have h2 : ((⌊(y + r) * N / L⌋ + 1 - ⌈(y - r) * N / L⌉).toNat : ℝ) ≤ 2 * r * N / L + 1 := by
    have b1 := Int.floor_le ((y + r) * N / L)
    have b2 := Int.le_ceil ((y - r) * N / L)
    have e : 2 * r * N / L = (y + r) * N / L - (y - r) * N / L := by ring
    have h0 : 0 ≤ 2 * r * N / L + 1 := by positivity
    rcases le_total 0 (⌊(y + r) * N / L⌋ + 1 - ⌈(y - r) * N / L⌉) with h | h
    · have : ((⌊(y + r) * N / L⌋ + 1 - ⌈(y - r) * N / L⌉).toNat : ℝ) = ((⌊(y + r) * N / L⌋ + 1 - ⌈(y - r) * N / L⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [this, e]
      push_cast
      linarith
    · rw [Int.toNat_of_nonpos h]; simpa using h0
  exact (by exact_mod_cast hcard : (s.card : ℝ) ≤ _).trans h2

/-! ## The pieces -/

/-- The point number `j` of `J`. -/
def node (L : ℝ) (J : ℕ) (j : Fin J) : ℝ := (j : ℕ) * (L / J)

/-- The sum of the bumps. -/
def bumpSum (hL : 0 < L) (J : ℕ) (x : ℝ) : ℝ := ∑ j, (bump hL (node L J j) (L / J)).1 x

section pieces

variable (hL : 0 < L) {J : ℕ} (hJ : 2 ≤ J)

include hL hJ in
theorem width_le : L / J ≤ L / 2 := div_le_div_of_nonneg_left hL.le two_pos (by exact_mod_cast hJ)

include hL hJ in
/-- Every point of the circle is near a node. -/
theorem exists_node (x : ℝ) : ∃ j : Fin J, circDist L x (node L J j) < L / J := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hw : 0 < L / J := by positivity
  set m := round (x / (L / J)) with hm
  have hJz : (0 : ℤ) < J := by exact_mod_cast (by omega : 0 < J)
  have hj0 : 0 ≤ m % J := Int.emod_nonneg _ hJz.ne'
  have hj1 : m % J < J := Int.emod_lt_of_pos _ hJz
  refine ⟨⟨(m % J).toNat, by omega⟩, ?_⟩
  have e1 : ((((m % J).toNat : ℕ) : ℤ) : ℝ) = ((m % J : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg hj0]
  have e2 : (m : ℝ) = ((m % J : ℤ) : ℝ) + J * ((m / J : ℤ) : ℝ) := by exact_mod_cast (Int.emod_add_mul_ediv m J).symm
  have e3 : circDist L x (node L J ⟨(m % J).toNat, by omega⟩) = circDist L x (m * (L / J)) := by
    have e4 : x - node L J ⟨(m % J).toNat, by omega⟩ = (x - m * (L / J)) + (m / J : ℤ) • L := by
      have e5 : node L J ⟨(m % J).toNat, by omega⟩ = ((m % J : ℤ) : ℝ) * (L / J) := by
        rw [node, ← e1]; rfl
      rw [e5, e2, zsmul_eq_mul]
      field_simp
      ring
    rw [circDist, circDist, e4, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [e3]
  refine (circDist_le_abs _ _).trans_lt ?_
  have h1 := abs_sub_round (x / (L / J))
  have h2 : x - m * (L / J) = (x / (L / J) - round (x / (L / J))) * (L / J) := by rw [sub_mul, div_mul_cancel₀ _ hw.ne']
  rw [h2, abs_mul, abs_of_pos hw]
  nlinarith

include hJ in
theorem bumpSum_pos (x : ℝ) : 0 < bumpSum hL J x := by
  obtain ⟨j, hj⟩ := exists_node hL hJ x
  have h1 : (bump hL (node L J j) (L / J)).1 x ≠ 0 := (bump_pos_iff hL _ (by positivity) (width_le hL hJ) x).2 hj
  exact Finset.sum_pos' (fun i _ => bump_nonneg hL _ _ _) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (bump_nonneg hL _ _ _) h1.symm⟩

/-- **The test function cut to the arc around the point number `j`.** -/
def piece (j : Fin J) (h : Test L) : Test L :=
  ⟨fun x => (bump hL (node L J j) (L / J)).1 x / bumpSum hL J x * h.1 x,
    ((bump hL (node L J j) (L / J)).2.1.div (ContDiff.sum fun i _ => (bump hL (node L J i) (L / J)).2.1) fun x => (bumpSum_pos hL hJ x).ne').mul h.2.1, fun x => by
      show (bump hL (node L J j) (L / J)).1 (x + L) / bumpSum hL J (x + L) * h.1 (x + L) = _
      have e : bumpSum hL J (x + L) = bumpSum hL J x := Finset.sum_congr rfl fun i _ => (bump hL (node L J i) (L / J)).2.2 x
      rw [e, h.2.2, (bump hL (node L J j) (L / J)).2.2]⟩

theorem piece_apply (j : Fin J) (h : Test L) (x : ℝ) : (piece hL hJ j h).1 x = (bump hL (node L J j) (L / J)).1 x / bumpSum hL J x * h.1 x := rfl

theorem sum_apply_test {ι : Type*} (s : Finset ι) (h : ι → Test L) (x : ℝ) : (∑ j ∈ s, h j).1 x = ∑ j ∈ s, (h j).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- **The pieces add up to the test function.** -/
theorem sum_piece (h : Test L) : ∑ j, piece hL hJ j h = h := Subtype.ext (funext fun x => by
  rw [sum_apply_test]
  simp only [piece_apply]
  rw [← Finset.sum_mul, ← Finset.sum_div]
  show bumpSum hL J x / bumpSum hL J x * h.1 x = h.1 x
  rw [div_self (bumpSum_pos hL hJ x).ne', one_mul])

theorem abs_piece_le (j : Fin J) (h : Test L) (x : ℝ) : |(piece hL hJ j h).1 x| ≤ |h.1 x| := by
  have h1 := bumpSum_pos hL hJ x
  have h2 : (bump hL (node L J j) (L / J)).1 x ≤ bumpSum hL J x :=
    Finset.single_le_sum (f := fun j => (bump hL (node L J j) (L / J)).1 x) (fun i _ => bump_nonneg hL _ _ _) (Finset.mem_univ j)
  rw [piece_apply, abs_mul, abs_of_nonneg (div_nonneg (bump_nonneg hL _ _ _) h1.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ h2 h1.le)

theorem piece_supp {j : Fin J} {h : Test L} {x : ℝ} (hx : (piece hL hJ j h).1 x ≠ 0) : circDist L x (node L J j) < L / J := by
  refine (bump_pos_iff hL _ (by positivity) (width_le hL hJ) x).1 fun h0 => hx ?_
  rw [piece_apply, h0, zero_div, zero_mul]

/-- **Pieces of distant points have distant supports.** -/
theorem piece_apart {j l : Fin J} (hjl : 3 * (L / J) ≤ circDist L (node L J j) (node L J l)) (h k : Test L) : Apart (piece hL hJ j h) (piece hL hJ l k) (L / J) := fun x y hx hy => by
  have h1 := piece_supp hL hJ hx
  have h2 := piece_supp hL hJ hy
  have t1 := circDist_triangle (L := L) (node L J j) x (node L J l)
  have t2 := circDist_triangle (L := L) x y (node L J l)
  rw [circDist_comm (node L J j) x] at t1
  linarith

include hL hJ in
open Classical in
/-- **Every piece has at most `7` neighbours**, itself among them. -/
theorem card_neighbours_le (j : Fin J) :
    ((Finset.univ.filter fun l : Fin J => ¬ 3 * (L / J) ≤ circDist L (node L J j) (node L J l)).card : ℝ) ≤ 7 := by
  have hJ0 : 0 < J := by omega
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ0
  refine (card_near_le hL hJ0 (node L J j) (r := 3 * (L / J)) (by positivity) _ fun l hl => ?_).trans (le_of_eq ?_)
  · rw [Finset.mem_filter, not_le, circDist_comm] at hl
    exact hl.2.le
  · field_simp; norm_num

end pieces

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.card_near_le
#print axioms RH.GravityLaw.CircleTime.sum_piece
#print axioms RH.GravityLaw.CircleTime.piece_apart
#print axioms RH.GravityLaw.CircleTime.card_neighbours_le
