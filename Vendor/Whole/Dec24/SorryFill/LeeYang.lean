import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.LeeYangNSpinFull
import Theorems.Thm_RH_Ruelle_NSpinFull_ruelle_core

/-!
# Ruelle's polydisc bound from the Lee–Yang theorem

`YMClosure.LeeYangNSpinFull.ruelle_polydisc_bound`
(`Vendor/Whole/Nov17/ThesisFinalX15SelfEnergySynthesis/YMClosure/LeeYangNSpinFull.lean`, left as `sorry` citing Ruelle
2010, Thm 3) splits the `(n + 1)`-spin Ising polynomial at its last spin, `Z = P₀ + z_last Q₁`, and asks for
`‖Q₁(z)‖ ≤ ‖P₀(z)‖` on the open polydisc. The tree proves the Lee–Yang circle theorem for every finite ferromagnet:
`RH.Ruelle.NSpinFull.ruelle_core` (`Theorems/Thm_RH_Ruelle_NSpinFull_ruelle_core.lean`, proved in
`Vendor.Nov01.Ruelle.NSpinFull` by Asano contraction and edge induction): `isingZ n J β z ≠ 0` when `β > 0`, `J ≥ 0`
symmetric and every `‖z k‖ < 1`. Its weights are `exp(−2β · cut)`, the polydisc bound's `exp(−β · cut)`, so the bound is
`ruelle_core` at `β / 2`.

The join: if `‖P₀‖ < ‖Q₁‖`, put `t = −P₀/Q₁` (so `‖t‖ < 1`) in the last spin. `P₀`, `Q₁` do not depend on the last spin,
and the Ising polynomial at the new point is `P₀ + t Q₁ = 0`, against `ruelle_core`. It does not use RH.
-/

set_option autoImplicit false

noncomputable section

open Complex

namespace RH.SorryFill.LeeYang

/-- **The split of the Ising polynomial at the last spin.** With `z' = z` updated to `t` at the last spin, the Ising
polynomial of `ruelle_core` at `β / 2` is `t Q₁(z) + P₀(z)`. -/
theorem isingZ_update_last (n : ℕ) (W : Fin (n + 1) → Fin (n + 1) → ℝ) (β : ℝ) (z : Fin (n + 1) → ℂ) (t : ℂ) :
    RH.Ruelle.NSpinFull.isingZ (n + 1) W (β / 2) (Function.update z (Fin.last n) t) =
      t * (∑ S ∈ Finset.univ.filter (fun S => Fin.last n ∈ S),
        (∏ i ∈ S.erase (Fin.last n), z i) *
        ↑(Real.exp (-β * ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, W i j))) +
      ∑ S ∈ Finset.univ.filter (fun S => Fin.last n ∉ S),
        (∏ i ∈ S, z i) *
        ↑(Real.exp (-β * ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, W i j)) := by
  have hw : ∀ S : Finset (Fin (n + 1)),
      Real.exp (-2 * (β / 2) * ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, W i j) =
        Real.exp (-β * ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, W i j) := fun S => by
    congr 1
    ring
  unfold RH.Ruelle.NSpinFull.isingZ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => Fin.last n ∈ S), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hl : Fin.last n ∈ S := (Finset.mem_filter.mp hS).2
    rw [← Finset.mul_prod_erase S _ hl, Function.update_self, hw S]
    have h2 : ∏ i ∈ S.erase (Fin.last n), Function.update z (Fin.last n) t i =
        ∏ i ∈ S.erase (Fin.last n), z i :=
      Finset.prod_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [h2]
    ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hl : Fin.last n ∉ S := (Finset.mem_filter.mp hS).2
    have h2 : ∏ i ∈ S, Function.update z (Fin.last n) t i = ∏ i ∈ S, z i :=
      Finset.prod_congr rfl fun i hi => Function.update_of_ne (fun h : i = Fin.last n => hl (h ▸ hi)) _ _
    rw [h2, hw S]

/-- **Ruelle's polydisc bound (`YMClosure.LeeYangNSpinFull.ruelle_polydisc_bound`).** For `β > 0`, `W ≥ 0` symmetric and
`z` in the open polydisc, the last-spin coefficients of the `(n + 1)`-spin Ising polynomial satisfy `‖Q₁(z)‖ ≤ ‖P₀(z)‖`.
From the Lee–Yang theorem `RH.Ruelle.NSpinFull.ruelle_core` at `β / 2` and `isingZ_update_last`. Not RH. -/
theorem ruelle_polydisc_bound : type_of% @YMClosure.LeeYangNSpinFull.ruelle_polydisc_bound := by
  intro n W β hβ hW_nonneg hW_symm z hz Q₁ P₀
  by_contra hlt
  push Not at hlt
  have hQ : Q₁ ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg _))
  set t : ℂ := -P₀ / Q₁ with ht_def
  have ht : ‖t‖ < 1 := by
    rw [ht_def, norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hQ)]
    exact hlt
  have hz' : ∀ k, ‖Function.update z (Fin.last n) t k‖ < 1 := by
    intro k
    by_cases hk : k = Fin.last n
    · subst hk
      rw [Function.update_self]
      exact ht
    · rw [Function.update_of_ne hk]
      exact hz k
  refine RH.Ruelle.NSpinFull.ruelle_core (n + 1) W (β / 2) (by positivity) hW_nonneg hW_symm _ hz' ?_
  rw [isingZ_update_last n W β z t]
  change t * Q₁ + P₀ = 0
  rw [ht_def]
  field_simp
  ring

end RH.SorryFill.LeeYang

#print axioms RH.SorryFill.LeeYang.ruelle_polydisc_bound
