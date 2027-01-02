import Vendor.Whole.Jan01.ShrinkingPair.Holonomy
import Mathlib.Analysis.Analytic.Order

/-!
# `N` bodies side by side have exactly `N − 1` dark places

The force of `N` bodies side by side at the speed of light is `Σ m_j/(ζ − a_j)` (`RH.ShrinkingPair.Holonomy.pole`), and where it is dark a body at rest stays at rest (`rest_iff_dark`). `RH.ShrinkingPair.Holonomy.dark_count` has at most `N − 1` such places. Here the count is exact.

* `topForce`: the force times the product of all `ζ − a_i`, a polynomial. **`dark_iff`**: its roots are the dark places.
* **`dark_exact`**: if the energies are not zero and do not add up to zero, the orders of the zeros of the force at the dark places add up to exactly `N − 1`.
* **`dark_fewer`**: if the energies add up to zero, they add up to at most `N − 2`: one dark place has gone to infinity.

**What it teaches.** It is a balance again: the force has `N` poles, `N − 1` zeros and, seen from far, `M/ζ` with `M` the whole energy. Take the energy away and the far end is dark too.

**Triviality check.** A polynomial of degree `N − 1` has `N − 1` roots; the leading coefficient is the sum of the energies. New over the tree is the word "exactly", and what it asks.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.DarkPlaces

open Polynomial Filter Topology RH.ShrinkingPair.Holonomy
open scoped Classical

variable {ι : Type*} {s : Finset ι} {m : ι → ℝ} {a : ι → ℂ}

/-- The force times the product of all `ζ − a_i`. -/
def topForce (s : Finset ι) (m : ι → ℝ) (a : ι → ℂ) : ℂ[X] := ∑ j ∈ s, C (m j : ℂ) * ∏ i ∈ s.erase j, (X - C (a i))

theorem eval_top (ζ : ℂ) : (topForce s m a).eval ζ = ∑ j ∈ s, (m j : ℂ) * ∏ i ∈ s.erase j, (ζ - a i) := by simp [topForce, eval_finsetSum, eval_prod]

/-- Off the bodies it is the force times the product. -/
theorem eval_off {ζ : ℂ} (hz : ∀ j ∈ s, ζ ≠ a j) : (topForce s m a).eval ζ = pole s m a ζ * ∏ i ∈ s, (ζ - a i) := by
  rw [eval_top, pole, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase s _ hj]
  have := sub_ne_zero.2 (hz j hj)
  field_simp

/-- At a body it is not zero. -/
theorem eval_body (hm : ∀ j ∈ s, m j ≠ 0) (ha : Set.InjOn a s) {k : ι} (hk : k ∈ s) : (topForce s m a).eval (a k) ≠ 0 := by
  have h1 : (topForce s m a).eval (a k) = (m k : ℂ) * ∏ i ∈ s.erase k, (a k - a i) := by
    rw [eval_top]
    refine Finset.sum_eq_single_of_mem k hk fun j hj hjk => ?_
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjk.symm, hk⟩) (sub_self _), mul_zero]
  rw [h1]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hm k hk)) (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun e =>
    Finset.ne_of_mem_erase hi (ha (Finset.mem_of_mem_erase hi) hk e.symm))

theorem top_ne_zero (hm : ∀ j ∈ s, m j ≠ 0) (ha : Set.InjOn a s) (hs : s.Nonempty) : topForce s m a ≠ 0 := fun h => by
  obtain ⟨k, hk⟩ := hs
  exact eval_body hm ha hk (by rw [h, eval_zero])

/-- **The roots are the dark places.** -/
theorem dark_iff (hm : ∀ j ∈ s, m j ≠ 0) (ha : Set.InjOn a s) (hs : s.Nonempty) {ζ : ℂ} :
    ζ ∈ (topForce s m a).roots ↔ (∀ j ∈ s, ζ ≠ a j) ∧ pole s m a ζ = 0 := by
  rw [mem_roots (top_ne_zero hm ha hs), IsRoot.def]
  constructor
  · intro h
    have hz : ∀ j ∈ s, ζ ≠ a j := fun j hj e => eval_body hm ha hj (e ▸ h)
    rw [eval_off hz] at h
    exact ⟨hz, (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hz i hi))⟩
  · rintro ⟨hz, h⟩; rw [eval_off hz, h, zero_mul]

theorem term_degree {j : ι} (hj : j ∈ s) : (∏ i ∈ s.erase j, (X - C (a i))).natDegree = s.card - 1 := by
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp [Finset.card_erase_of_mem hj]

theorem top_degree_le : (topForce s m a).natDegree ≤ s.card - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun _ hj => (natDegree_C_mul_le _ _).trans (term_degree hj).le

/-- **The leading coefficient is the whole energy.** -/
theorem top_coeff : (topForce s m a).coeff (s.card - 1) = ((∑ j ∈ s, m j : ℝ) : ℂ) := by
  rw [topForce, finsetSum_coeff, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : (∏ i ∈ s.erase j, (X - C (a i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  rw [coeff_C_mul, ← term_degree (a := a) hj, h.coeff_natDegree, mul_one]

/-- At a dark place the order of the zero of the force is the multiplicity of the root. -/
theorem order_eq (hm : ∀ j ∈ s, m j ≠ 0) (ha : Set.InjOn a s) (hs : s.Nonempty) {ζ : ℂ} (hz : ∀ j ∈ s, ζ ≠ a j) :
    analyticOrderAt (pole s m a) ζ = (topForce s m a).rootMultiplicity ζ := by
  set P := topForce s m a
  have hP : P ≠ 0 := top_ne_zero hm ha hs
  obtain ⟨q, hq, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP ζ
  have hq0 : q.eval ζ ≠ 0 := fun h => hd (dvd_iff_isRoot.2 h)
  have hp0 : ∏ i ∈ s, (ζ - a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hz i hi)
  have near : ∀ᶠ z in 𝓝 ζ, ∀ j ∈ s, z ≠ a j := (Filter.eventually_all_finset s).2 fun j hj => isOpen_ne.mem_nhds (hz j hj)
  have den : AnalyticAt ℂ (fun z => ∏ i ∈ s, (z - a i)) ζ := Finset.analyticAt_fun_prod s fun i _ => analyticAt_id.sub analyticAt_const
  have num : AnalyticAt ℂ (fun z => q.eval z) ζ := q.differentiable.analyticAt ζ
  have pol : AnalyticAt ℂ (pole s m a) ζ := by
    show AnalyticAt ℂ (fun z => ∑ j ∈ s, (m j : ℂ) / (z - a j)) ζ
    exact Finset.analyticAt_fun_sum s fun j hj => analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 (hz j hj))
  rw [pol.analyticOrderAt_eq_natCast]
  refine ⟨fun z => q.eval z / ∏ i ∈ s, (z - a i), num.div den hp0, div_ne_zero hq0 hp0, ?_⟩
  filter_upwards [near] with z h
  have hz0 : ∏ i ∈ s, (z - a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (h i hi)
  have e := eval_off (m := m) h
  have e' : P.eval z = (z - ζ) ^ P.rootMultiplicity ζ * q.eval z := by
    conv_lhs => rw [hq]
    simp
  rw [smul_eq_mul, mul_div_assoc', ← e', eq_div_iff hz0]
  exact e.symm

theorem order_sum (hm : ∀ j ∈ s, m j ≠ 0) (ha : Set.InjOn a s) (hs : s.Nonempty) :
    ∑ ζ ∈ (topForce s m a).roots.toFinset, analyticOrderNatAt (pole s m a) ζ = (topForce s m a).natDegree := by
  rw [(IsAlgClosed.splits (topForce s m a)).natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq]
  refine Finset.sum_congr rfl fun ζ hζ => ?_
  rw [count_roots, analyticOrderNatAt, order_eq hm ha hs ((dark_iff hm ha hs).1 (Multiset.mem_toFinset.1 hζ)).1, ENat.toNat_natCast]

/-- **Exactly `N − 1` dark places**, each counted with the order of the zero of the force, if the whole energy is not zero. -/
theorem dark_exact (hm : ∀ j ∈ s, m j ≠ 0) (ha : Set.InjOn a s) (ht : ∑ j ∈ s, m j ≠ 0) :
    ∃ D : Finset ℂ, (∀ ζ, ζ ∈ D ↔ (∀ j ∈ s, ζ ≠ a j) ∧ pole s m a ζ = 0) ∧ ∑ ζ ∈ D, analyticOrderNatAt (pole s m a) ζ = s.card - 1 := by
  have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => ht (by rw [h, Finset.sum_empty])
  refine ⟨(topForce s m a).roots.toFinset, fun ζ => by rw [Multiset.mem_toFinset, dark_iff hm ha hs], ?_⟩
  rw [order_sum hm ha hs]
  refine le_antisymm top_degree_le (le_natDegree_of_ne_zero ?_)
  rw [top_coeff]; exact Complex.ofReal_ne_zero.2 ht

/-- **If the energies add up to zero there is at least one dark place fewer.** -/
theorem dark_fewer (hm : ∀ j ∈ s, m j ≠ 0) (ha : Set.InjOn a s) (hs : s.Nonempty) (ht : ∑ j ∈ s, m j = 0) :
    ∃ D : Finset ℂ, (∀ ζ, ζ ∈ D ↔ (∀ j ∈ s, ζ ≠ a j) ∧ pole s m a ζ = 0) ∧ ∑ ζ ∈ D, analyticOrderNatAt (pole s m a) ζ + 2 ≤ s.card := by
  refine ⟨(topForce s m a).roots.toFinset, fun ζ => by rw [Multiset.mem_toFinset, dark_iff hm ha hs], ?_⟩
  rw [order_sum hm ha hs]
  have h0 : (topForce s m a).coeff (s.card - 1) = 0 := by rw [top_coeff, ht, Complex.ofReal_zero]
  have h1 : (topForce s m a).natDegree ≠ s.card - 1 := fun e => top_ne_zero hm ha hs (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, e, h0]))
  have h2 := top_degree_le (s := s) (m := m) (a := a)
  have h3 := hs.card_pos
  omega

end RH.NightSpace.DarkPlaces

#print axioms RH.NightSpace.DarkPlaces.dark_iff
#print axioms RH.NightSpace.DarkPlaces.top_coeff
#print axioms RH.NightSpace.DarkPlaces.order_eq
#print axioms RH.NightSpace.DarkPlaces.dark_exact
#print axioms RH.NightSpace.DarkPlaces.dark_fewer
