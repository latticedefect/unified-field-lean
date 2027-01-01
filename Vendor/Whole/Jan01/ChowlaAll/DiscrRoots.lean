import Vendor.Whole.Jan01.ChowlaAll.Defs

/-!
# Part D1: `disc(g + s)` as a product over the critical points

For monic `g` of degree `n ≥ 1` over an algebraically closed field, `disc(g + s) = ± Res(g + s, g')` and
`Res(g + s, g') = ± lc(g')ⁿ ∏_{g'(ρ) = 0} (g(ρ) + s)`, the roots of `g'` with multiplicity (Carmon–Rudnick (2.15)–(2.17),
both when the characteristic divides `n` and when it does not).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaAll

open Polynomial

/-- Raising the formal degree of the left argument over its true degree, against a monic right argument of
degree `n`: each step multiplies by `(-1)ⁿ`. -/
lemma resultant_left_deg_add {K : Type*} [Field K] (f G : K[X]) (n : ℕ) (hG : G.coeff n = 1)
    (k : ℕ) : resultant f G (f.natDegree + k) n = ((-1) ^ n) ^ k * resultant f G f.natDegree n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, resultant_succ_left_deg f G _ n (by omega), ih, hG, pow_succ]
    ring

/-- **The discriminant along a line of constant terms.** -/
theorem discr_add_C_eq {K : Type*} [Field K] [IsAlgClosed K] {g : K[X]} (hg : g.Monic) (hn : 1 ≤ g.natDegree)
    (hg' : derivative g ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ s : K, discr (g + C s) = c * ((derivative g).roots.map (fun ρ => g.eval ρ + s)).prod := by
  set n := g.natDegree with hn_def
  set d := derivative g with hd
  have hde : d.natDegree ≤ n - 1 := by
    rw [hd]; exact (natDegree_derivative_le g)
  set σ : K := (-1) ^ (n * (n - 1) / 2)
  have hσ : σ * σ = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  refine ⟨σ * (-1) ^ (n * (n - 1)) * ((-1) ^ n) ^ (n - 1 - d.natDegree) * d.leadingCoeff ^ n, ?_, ?_⟩
  · have : d.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg'
    simp [σ, this]
  intro s
  set G := g + C s with hGdef
  have hGn : G.natDegree = n := natDegree_add_C
  have hGm : G.Monic := hg.add_of_left (lt_of_le_of_lt degree_C_le (by
    rw [degree_eq_natDegree hg.ne_zero]; exact_mod_cast (show 0 < g.natDegree by omega)))
  have hGd : derivative G = d := by simp [G, hd]
  have hGpos : 0 < G.degree := by
    rw [← natDegree_pos_iff_degree_pos, hGn]; omega
  have h1 := resultant_deriv hGpos
  rw [hGn, hGd, hGm.leadingCoeff, mul_one] at h1
  -- `discr G = σ * Res(G, d)`
  have h2 : discr G = σ * resultant G d n (n - 1) := by
    rw [h1, ← mul_assoc, hσ, one_mul]
  rw [h2, resultant_comm]
  have hcoeff : G.coeff n = 1 := by rw [← hGn]; exact hGm.coeff_natDegree
  have h3 := resultant_left_deg_add d G n hcoeff (n - 1 - d.natDegree)
  rw [show d.natDegree + (n - 1 - d.natDegree) = n - 1 by omega] at h3
  rw [h3, resultant_eq_prod_eval d G n hGn.le (IsAlgClosed.splits d)]
  have : (d.roots.map G.eval) = d.roots.map (fun ρ => g.eval ρ + s) := by
    apply Multiset.map_congr rfl; intro x _; simp [G]
  rw [this]
  ring

#print axioms discr_add_C_eq

end RH.ChowlaAll
