import Vendor.Whole.Dec25.EichlerLink.Link

/-!
# Eichler's link at level 2, C5: the instance `n = 6` by the kernel

`invDim 6 = 1`, `heckeTr 6 2 = −192`, `heckeTr 6 3 = 288`; so by `eichler_link_one` the single normalized Hecke eigenform
`g` of weight 8 on `Γ₀(2)` given by the link has `a(2) = −8`, `a(3) = 12` (the newform `2.8.a.a`; ym_gap's `spin_three`).

**Route.** `sum_S_eq_box`: the Hurwitz quaternions of norm `k` are, in doubled coordinates, the points of `ℤ⁴` of norm
`4k` (in any box `[−B, B]⁴` with `4k < (B + 1)²`), as Part A's `sum_S_one_eq_T4` does for `k = 1`; the sum of
`symTrace 6 t k` over those points is then computed by the kernel (`decide +kernel`, on `7⁴` points at most).

**Used by name.** `Vendor/Nov02/DLadderFour.lean`: `S`, `mem_S`, `dbl`, `sq4_dbl`, `dbl_injective`, `exists_dbl`, `V4`,
`sq4`; Part A: `heckeTr`, `htr` (`htr x = (dbl x).1`), `invDim_checks`; the tree's `RH.LefschetzTau.symTrace`;
`Link.lean`: `eichler_link_one`.

The instances: Part A's import brings grh-compact's `Classical.decEq` instance; it is erased here (so the kernel decides
equality of integers by `Int.decEq`) and the computable equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.EichlerLink

open RH.EichlerHurwitz RH.DLadder.Four Finset CongruenceSubgroup UpperHalfPlane

/-- The points of `ℤ⁴` of norm `4k` in the box `[−B, B]⁴`. -/
def box (B : ℤ) (k : ℕ) : Finset V4 :=
  (Icc (-B) B ×ˢ Icc (-B) B ×ˢ Icc (-B) B ×ˢ Icc (-B) B).filter (fun v : V4 => sq4 v = 4 * (k : ℤ))

/-- **The Hurwitz quaternions of norm `k` are the points of `ℤ⁴` of norm `4k`** (doubled coordinates), counted with any
function of the trace, in a box `[−B, B]⁴` with `4k < (B + 1)²`. -/
theorem sum_S_eq_box {M : Type*} [AddCommMonoid M] (k : ℕ) (B : ℤ) (hB0 : 0 ≤ B) (hB : 4 * (k : ℤ) < (B + 1) ^ 2)
    (f : ℤ → M) : ∑ x ∈ S k, f (htr x) = ∑ v ∈ box B k, f v.1 := by
  refine Finset.sum_bij (fun u _ => dbl u) (fun u hu => ?_) (fun u _ w _ h => dbl_injective h)
    (fun v hv => ?_) (fun u _ => rfl)
  · have h := sq4_dbl u
    rw [mem_S.mp hu] at h
    generalize dbl u = v at h ⊢
    obtain ⟨a, b, c, d⟩ := v
    simp only [sq4] at h
    rw [box, Finset.mem_filter]
    refine ⟨?_, h⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  · obtain ⟨x, hx1, hx2⟩ := exists_dbl (v := v) (k := k) (Finset.mem_filter.mp hv).2
    exact ⟨x, mem_S.mpr hx1, hx2⟩

theorem heckeTr_eq_box (n k : ℕ) (B : ℤ) (hB0 : 0 ≤ B) (hB : 4 * (k : ℤ) < (B + 1) ^ 2) :
    heckeTr n k = ∑ v ∈ box B k, RH.LefschetzTau.symTrace n v.1 k :=
  sum_S_eq_box k B hB0 hB (fun t => RH.LefschetzTau.symTrace n t k)

/-- `heckeTr 6 2 = −192`, by the kernel on the 24 points of norm 8. -/
theorem heckeTr_six_two : heckeTr 6 2 = -192 := by
  rw [heckeTr_eq_box 6 2 2 (by norm_num) (by norm_num)]
  decide +kernel

/-- `heckeTr 6 3 = 288`, by the kernel on the 96 points of norm 12. -/
theorem heckeTr_six_three : heckeTr 6 3 = 288 := by
  rw [heckeTr_eq_box 6 3 3 (by norm_num) (by norm_num)]
  decide +kernel

/-- **C5, the instance `n = 6`**: one invariant form, and the link's normalized Hecke eigenform `g` of weight 8 on
`Γ₀(2)` has `a(2) = −8` and `a(3) = 12` (`2.8.a.a`). -/
theorem eichler_link_six :
    invDim 6 = 1 ∧ heckeTr 6 2 = -192 ∧ heckeTr 6 3 = 288 ∧
      ∃ g : CuspForm (Gamma0 2) (((6 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((6 : ℕ) : ℤ) + 2) 2 g ∧
        (qExpansion 1 g).coeff 2 = -8 ∧ (qExpansion 1 g).coeff 3 = 12 := by
  have h6 : invDim 6 = 1 := invDim_checks.1
  obtain ⟨g, hg, hc⟩ := eichler_link_one (n := 6) (by norm_num) h6
  refine ⟨h6, heckeTr_six_two, heckeTr_six_three, g, hg, ?_, ?_⟩
  · have h := hc 2
    rw [heckeTr_six_two] at h
    push_cast at h
    linear_combination -h / 24
  · have h := hc 3
    rw [heckeTr_six_three] at h
    push_cast at h
    linear_combination -h / 24

end RH.EichlerLink

#print axioms RH.EichlerLink.sum_S_eq_box
#print axioms RH.EichlerLink.heckeTr_six_two
#print axioms RH.EichlerLink.heckeTr_six_three
#print axioms RH.EichlerLink.eichler_link_six
