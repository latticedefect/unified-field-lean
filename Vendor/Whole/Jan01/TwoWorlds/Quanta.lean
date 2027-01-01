import Vendor.Whole.Jan01.FrontPage.Two
import Vendor.Whole.Jan01.TwoWorlds.Clocks

/-!
# A world of many quanta, and the primes as one

**In plain words.** Take a list of single energies. A level of the new world says how many quanta sit at each, and its energy is their sum. If the single energies are `log 2, log 3, log 5, …`, a level is a whole number written as a product of primes, and its energy is the log of the number.
So the gas of primes and the world of the energies `log 1, log 2, log 3, …` are one world: that is unique factorisation.

* **`sameOf`**: two worlds with one list of energies are one world.
* `gas ε`: the world of many quanta over the energies `ε`.
* **`gas_bounded`**: for positive `ε` and `β > 0` the gas can be warm at `1/β` iff the sum of one single quantum, `∑ e^{−βε i}`, is finite. **`gas_part`**: its sum `Z` is the product of the sums of the single energies, `∏ (1 − e^{−βε i})⁻¹`.
* **`primes_are_a_gas`**: `gas (log p)` and `RH.FrontPage.primes` are the `Same`. `primes_one_quantum`: so the primes can be warm at `1/β` exactly if `∑ p^{−β}` is finite.

**What was there.** For the primes: `Z = ζ` (`bcZ_eq_zeta`), the Euler product (`bcEuler`), one prime's factor (`bc_local_factor`), `∑ p^{−β} < ∞ ↔ β > 1` (`primes_gas_summable_iff`), all in `Nov01/BCPartition.lean`, and the gas beyond its pole (`boson_gas`, `Dec31/PrimonGas/Gas.lean`).
New here is the map of worlds, and the two statements for any list of energies.

**Triviality.** `sameOf` is a change of names; the map `primes_are_a_gas` is Mathlib's `PNat.factorMultisetEquiv`. The gas is Bose's.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoWorlds

open Complex Set Filter RH.ThermalFlow RH.FrontPage

open scoped Topology InnerProductSpace

/-! ## 1. One list of energies, one world -/

/-- **Two worlds with one list of energies are one world.** -/
def sameOf (W W' : World.{0, 0}) (σ : W.Level ≃ W'.Level) (h : ∀ i, W'.energy (σ i) = W.energy i) : Same W W' :=
  have hd : ⊤ ≤ (Submodule.span ℂ (range fun i => W'.level (σ i))).topologicalClosure := by
    have : range (fun i => W'.level (σ i)) = range W'.level := σ.surjective.range_comp _
    rw [this, W'.level.dense_span]
  have ho : Orthonormal ℂ fun i => W'.level (σ i) := W'.level.orthonormal.comp _ σ.injective
  have hm : ∀ i, (W.level.repr.trans (HilbertBasis.mk ho hd).repr.symm) (W.level i) = W'.level (σ i) := fun i => by
    classical
    rw [LinearIsometryEquiv.trans_apply, W.level.repr_self, HilbertBasis.repr_symm_single, HilbertBasis.coe_mk]
  { map := W.level.repr.trans (HilbertBasis.mk ho hd).repr.symm
    keeps := fun t x => by
      obtain ⟨M, hM⟩ : ∃ M, M = W.level.repr.trans (HilbertBasis.mk ho hd).repr.symm := ⟨_, rfl⟩
      rw [← hM] at hm ⊢
      refine ext_basis W'.level fun j => ?_
      obtain ⟨i, rfl⟩ := σ.surjective j
      rw [coef_clock W'.turns, ← hm, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, coef_clock W.turns, h] }

/-! ## 2. Many quanta -/

section gas

variable {ι : Type} (ε : ι → ℝ)

/-- The energy of `n i` quanta at each `ε i`. -/
def sumE (n : ι →₀ ℕ) : ℝ := n.sum fun i k => k * ε i

theorem sumE_add (m n : ι →₀ ℕ) : sumE ε (m + n) = sumE ε m + sumE ε n :=
  Finsupp.sum_add_index' (fun i => by simp) fun i a b => by push_cast; ring

theorem sumE_single (i : ι) (k : ℕ) : sumE ε (Finsupp.single i k) = k * ε i := Finsupp.sum_single_index (by simp)

/-- **The world of many quanta** over a list of single energies. -/
def gas : World.{0, 0} := World.ofEnergies (sumE ε)

variable {ε} {β : ℝ}

theorem wt_add (m n : ι →₀ ℕ) : wt (sumE ε) β (m + n) = wt (sumE ε) β m * wt (sumE ε) β n := by
  rw [wt, wt, wt, sumE_add, ← Real.exp_add]; congr 1; ring

theorem wt_single (i : ι) (k : ℕ) : wt (sumE ε) β (Finsupp.single i k) = wt ε β i ^ k := by
  rw [wt, wt, sumE_single, ← Real.exp_nat_mul]; congr 1; ring

theorem wt_lt_one (h : ∀ i, 0 < ε i) (hβ : 0 < β) (i : ι) : wt ε β i < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hβ (h i)))

open Classical in
/-- **The gas with finitely many of the energies open.** -/
theorem gas_finite (h : ∀ i, 0 < ε i) (hβ : 0 < β) (S : Finset ι) :
    HasSum (fun n : ι →₀ ℕ => if n.support ⊆ S then wt (sumE ε) β n else 0) (∏ i ∈ S, (1 - wt ε β i)⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : wt (sumE ε) β 0 = 1 := by simp [wt, sumE]
    have := hasSum_single (f := fun n : ι →₀ ℕ => if n.support ⊆ ∅ then wt (sumE ε) β n else 0) 0 fun n hn => by
      rw [if_neg]; intro hs; exact hn (Finsupp.support_eq_empty.1 (Finset.subset_empty.1 hs))
    simpa [h0] using this
  | insert a S ha ih =>
    have x0 := (wt_pos ε β a).le
    have g1 := hasSum_geometric_of_lt_one x0 (wt_lt_one h hβ a)
    have fn : ∀ n : ι →₀ ℕ, 0 ≤ if n.support ⊆ S then wt (sumE ε) β n else 0 := fun n => by split_ifs; exacts [(wt_pos _ _ _).le, le_rfl]
    have g3 : Summable fun p : ℕ × (ι →₀ ℕ) => wt ε β a ^ p.1 * (if p.2.support ⊆ S then wt (sumE ε) β p.2 else 0) :=
      Summable.mul_of_nonneg (f := fun k : ℕ => wt ε β a ^ k) (g := fun n : ι →₀ ℕ => if n.support ⊆ S then wt (sumE ε) β n else 0) g1.summable ih.summable (fun k => pow_nonneg x0 k) fn
    have g2 : HasSum (fun p : ℕ × (ι →₀ ℕ) => wt ε β a ^ p.1 * (if p.2.support ⊆ S then wt (sumE ε) β p.2 else 0)) ((1 - wt ε β a)⁻¹ * ∏ i ∈ S, (1 - wt ε β i)⁻¹) :=
      HasSum.mul (f := fun k : ℕ => wt ε β a ^ k) (g := fun n : ι →₀ ℕ => if n.support ⊆ S then wt (sumE ε) β n else 0) g1 ih g3
    rw [Finset.prod_insert ha]
    refine (hasSum_iff_hasSum_of_ne_zero_bij (fun p => p.1.2 + Finsupp.single a p.1.1) ?_ ?_ ?_).2 g2
    · rintro ⟨⟨k, m⟩, hp⟩ ⟨⟨k', m'⟩, hp'⟩ he
      have sm : m.support ⊆ S := by by_contra hs; exact hp (by simp [hs])
      have sm' : m'.support ⊆ S := by by_contra hs; exact hp' (by simp [hs])
      have ma : m a = 0 := Finsupp.notMem_support_iff.1 fun hh => ha (sm hh)
      have ma' : m' a = 0 := Finsupp.notMem_support_iff.1 fun hh => ha (sm' hh)
      have he : m + Finsupp.single a k = m' + Finsupp.single a k' := he
      have k1 : k = k' := by simpa [ma, ma'] using DFunLike.congr_fun he a
      subst k1
      have := add_right_cancel he
      subst this; rfl
    · intro n hn
      have sn : n.support ⊆ insert a S := by by_contra hs; exact hn (if_neg hs)
      have se : (n.erase a).support ⊆ S := by rw [Finsupp.support_erase]; exact Finset.subset_insert_iff.1 sn
      refine ⟨⟨(n a, n.erase a), ?_⟩, Finsupp.erase_add_single a n⟩
      show _ * _ ≠ (0 : ℝ)
      rw [if_pos se]
      exact mul_ne_zero (pow_ne_zero _ (wt_pos _ _ _).ne') (wt_pos _ _ _).ne'
    · rintro ⟨⟨k, m⟩, hp⟩
      have sm : m.support ⊆ S := by by_contra hs; exact hp (by simp [hs])
      have s2 : (m + Finsupp.single a k).support ⊆ insert a S :=
        Finsupp.support_add.trans (Finset.union_subset (sm.trans (Finset.subset_insert _ _)) (Finsupp.support_single_subset.trans (by simp)))
      show (if (m + Finsupp.single a k).support ⊆ insert a S then _ else _) = wt ε β a ^ k * (if m.support ⊆ S then _ else _)
      rw [if_pos s2, if_pos sm, wt_add, wt_single, mul_comm]

/-- **The gas can be warm exactly if one single quantum can.** -/
theorem gas_bounded (h : ∀ i, 0 < ε i) (hβ : 0 < β) : (gas ε).Bounded β ↔ Summable (wt ε β) := by
  classical
  show Summable (wt (sumE ε) β) ↔ _
  constructor
  · intro hs
    refine (hs.comp_injective (Finsupp.single_left_injective (M := ℕ) one_ne_zero)).congr fun i => ?_
    rw [Function.comp_apply, wt_single, pow_one]
  · intro hs
    have x1 := wt_lt_one (β := β) h hβ
    have hy : Summable fun i => wt ε β i / (1 - wt ε β i) := by
      refine Summable.of_norm_bounded_eventually (hs.mul_left 2) ?_
      filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with i hi
      have p := wt_pos ε β i
      rw [Real.norm_of_nonneg (div_nonneg p.le (by linarith)), div_le_iff₀ (by linarith)]
      nlinarith
    refine summable_of_sum_le (c := Real.exp (∑' i, wt ε β i / (1 - wt ε β i))) (fun n => (wt_pos _ _ _).le) fun A => ?_
    let S := A.biUnion Finsupp.support
    have f0 : ∀ n : ι →₀ ℕ, 0 ≤ if n.support ⊆ S then wt (sumE ε) β n else 0 := fun n => by split_ifs; exacts [(wt_pos _ _ _).le, le_rfl]
    calc ∑ n ∈ A, wt (sumE ε) β n = ∑ n ∈ A, if n.support ⊆ S then wt (sumE ε) β n else 0 :=
          Finset.sum_congr rfl fun n hn => (if_pos (Finset.subset_biUnion_of_mem _ hn)).symm
      _ ≤ ∏ i ∈ S, (1 - wt ε β i)⁻¹ := sum_le_hasSum A (fun n _ => f0 n) (gas_finite h hβ S)
      _ ≤ ∏ i ∈ S, Real.exp (wt ε β i / (1 - wt ε β i)) := Finset.prod_le_prod (fun i _ => inv_nonneg.2 (by linarith [x1 i])) fun i _ => by
          have : (1 - wt ε β i)⁻¹ = wt ε β i / (1 - wt ε β i) + 1 := by have := (sub_pos.2 (x1 i)).ne'; field_simp; ring
          rw [this]; exact Real.add_one_le_exp _
      _ = Real.exp (∑ i ∈ S, wt ε β i / (1 - wt ε β i)) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (hy.sum_le_tsum S fun i _ => div_nonneg (wt_pos _ _ _).le (by linarith [x1 i]))

/-- **The sum of the gas is the product of the sums of its single energies.** -/
theorem gas_part (h : ∀ i, 0 < ε i) (hβ : 0 < β) (hs : Summable (wt ε β)) : HasProd (fun i => (1 - wt ε β i)⁻¹) (part (gas ε).energy β) := by
  classical
  have hZ : Summable (wt (sumE ε) β) := (gas_bounded h hβ).2 hs
  show Tendsto (fun S : Finset ι => ∏ i ∈ S, (1 - wt ε β i)⁻¹) atTop (𝓝 (∑' n, wt (sumE ε) β n))
  simp only [← fun S => (gas_finite h hβ S).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hZ (fun n => ?_) (Eventually.of_forall fun S n => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n.support] with S hS
    rw [if_pos hS]
  · split_ifs
    · rw [Real.norm_of_nonneg (wt_pos _ _ _).le]
    · rw [norm_zero]; exact (wt_pos _ _ _).le

end gas

/-! ## 3. The primes -/

/-- The energy of a list of primes is the log of their product. -/
theorem sumE_primes (s : PrimeMultiset) : sumE (fun p : Nat.Primes => Real.log (p : ℕ)) (Multiset.toFinsupp s) = Real.log ((s.prod : ℕ+) : ℕ) := by
  refine Multiset.induction_on (p := fun s : Multiset Nat.Primes => sumE (fun p : Nat.Primes => Real.log (p : ℕ)) (Multiset.toFinsupp s) = Real.log ((PrimeMultiset.prod s : ℕ+) : ℕ)) s ?_ fun p s ih => ?_
  · rw [map_zero]
    have : PrimeMultiset.prod (0 : Multiset Nat.Primes) = 1 := PrimeMultiset.prod_zero
    rw [this]; simp [sumE]
  · have h1 : PrimeMultiset.prod (p ::ₘ s) = (p : ℕ+) * PrimeMultiset.prod s := by
      rw [← Multiset.singleton_add]
      exact (PrimeMultiset.prod_add (PrimeMultiset.ofPrime p) s).trans (by rw [PrimeMultiset.prod_ofPrime])
    have h2 : (((p : ℕ+) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (p : ℕ+).ne_zero
    have h3 : ((PrimeMultiset.prod s : ℕ+) : ℝ) ≠ 0 := by exact_mod_cast (PrimeMultiset.prod s).ne_zero
    rw [← Multiset.singleton_add, map_add, sumE_add, Multiset.toFinsupp_singleton, sumE_single, ih, Multiset.singleton_add, h1, PNat.mul_coe, Nat.cast_mul, Real.log_mul h2 h3, Nat.cast_one, one_mul]
    rfl

/-- A whole number is a list of primes. -/
def factor : (Nat.Primes →₀ ℕ) ≃ ℕ := (Multiset.toFinsupp.symm.toEquiv.trans PNat.factorMultisetEquiv.symm).trans Equiv.pnatEquivNat

theorem factor_energy (n : Nat.Primes →₀ ℕ) : logE (factor n) = sumE (fun p : Nat.Primes => Real.log (p : ℕ)) n := by
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective n
  refine Eq.trans ?_ (sumE_primes s).symm
  rw [logE]
  have : factor (Multiset.toFinsupp s) = (PrimeMultiset.prod s : ℕ+).natPred := by
    show Equiv.pnatEquivNat (PrimeMultiset.prod (Multiset.toFinsupp.symm (Multiset.toFinsupp s))) = _
    rw [AddEquiv.symm_apply_apply]; rfl
  rw [this]
  congr 1
  exact_mod_cast PNat.natPred_add_one _

/-- **Unique factorisation: the gas with one kind of quantum for each prime is the world with the energies `log 1, log 2, log 3, …`.** -/
def primes_are_a_gas : Same (gas fun p : Nat.Primes => Real.log (p : ℕ)) primes := sameOf _ _ factor factor_energy

/-- **The primes can be warm exactly if one prime at a time can.** -/
theorem primes_one_quantum {β : ℝ} (hβ : 0 < β) : primes.Bounded β ↔ Summable fun p : Nat.Primes => (p : ℝ) ^ (-β) := by
  have h : ∀ p : Nat.Primes, 0 < Real.log (p : ℕ) := fun p => Real.log_pos (by exact_mod_cast p.2.one_lt)
  rw [← (primes_are_a_gas.warm hβ).1, gas_bounded h hβ]
  refine summable_congr fun p => ?_
  rw [wt, Real.rpow_def_of_pos (by exact_mod_cast p.2.pos)]
  congr 1; ring

end RH.TwoWorlds
