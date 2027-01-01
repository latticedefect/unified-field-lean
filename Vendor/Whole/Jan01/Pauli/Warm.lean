import Vendor.Whole.Jan01.TwoWorlds.Quanta
import Vendor.Whole.Dec28.RadiationEntropy.ModeSums
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Fermi's law: a warm world of quanta that exclude each other

**In plain words.** `RH.TwoWorlds.gas` is the world of many quanta that may share a place. Here each place holds one quantum or none. A level of the world is a finite set of places, its energy the sum of theirs. In the warm state the mean number at a place of the energy `ε` is `1/(e^{βε} + 1)`: Fermi's law, from exclusion and the warm state alone.

* `shy ε`: the world. **`shy_bounded`**: it can be warm exactly if the sum over one quantum is finite, like the gas. **`shy_part`**: its sum is `∏ (1 + e^{−βε})`.
* `filled W β h i`: the weight of the levels in which the place `i` is filled. **`shy_filled`**: it is `RH.RadiationEntropy.fermi (β ε i)`, which the tree had as a definition.
* **`primes_shy`**: for the energies `log p` the sum is `ζ(β)/ζ(2β)`, at every `β > 1`. (`RH.PrimonGas.fermion_gas` has the same quotient in the limit beyond the pole.)

Energies of either sign are allowed: a level below zero is more than half full.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Set Filter Topology RH.ThermalFlow RH.FrontPage RH.TwoWorlds

variable {ι : Type} (ε : ι → ℝ)

/-- **The world of quanta that exclude each other**, over the energies `ε`. -/
def shy : World.{0, 0} := World.ofEnergies fun S : Finset ι => ∑ i ∈ S, ε i

variable {ε} {β : ℝ}

theorem shy_wt (S : Finset ι) : wt (shy ε).energy β S = ∏ i ∈ S, wt ε β i := by
  show Real.exp (-(β * ∑ i ∈ S, ε i)) = ∏ i ∈ S, Real.exp (-(β * ε i))
  rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]

/-- **It can be warm exactly if one quantum can.** -/
theorem shy_bounded : (shy ε).Bounded β ↔ Summable (wt ε β) := by
  show Summable (wt (shy ε).energy β) ↔ _
  constructor
  · intro h
    refine (h.comp_injective (Finset.singleton_injective)).congr fun i => ?_
    exact (shy_wt {i}).trans (Finset.prod_singleton _ _)
  · intro h
    exact (summable_finsetProd_of_summable_nonneg (fun i => (wt_pos ε β i).le) h).congr fun S => (shy_wt S).symm

/-- **Its sum is `∏ (1 + e^{−βε})`.** -/
theorem shy_part (h : (shy ε).Bounded β) : HasProd (fun i => 1 + wt ε β i) (part (shy ε).energy β) := by
  refine hasProd_one_add_of_hasSum_prod ?_
  have := Summable.hasSum h
  exact this.congr_fun fun S => (shy_wt S).symm

/-- How far the place `i` is filled in the warm state: the weight of the levels that have it. -/
def filled (β : ℝ) (h : (shy ε).Bounded β) (i : ι) : ℝ :=
  open Classical in ∑' S : Finset ι, if i ∈ S then (((shy ε).warm β h).mean (jump (shy ε).level S S)).re else 0

/-- **Fermi's law**: a place of the energy `ε` is filled to `1/(e^{βε} + 1)`. -/
theorem shy_filled (h : (shy ε).Bounded β) (i : ι) : filled β h i = RH.RadiationEntropy.fermi (β * ε i) := by
  classical
  set Z := part (shy ε).energy β with hZ
  have Zp : 0 < Z := part_pos h
  have w : ∀ S : Finset ι, (((shy ε).warm β h).mean (jump (shy ε).level S S)).re = (∏ j ∈ S, wt ε β j) / Z := fun S => by
    have := therm_jump (e := (shy ε).level) h S
    show (therm (shy ε).level (shy ε).energy β h (jump (shy ε).level S S)).re = _
    rw [this, Complex.ofReal_re, shy_wt]
  have hs : Summable fun S : Finset ι => ∏ j ∈ S, wt ε β j := (show Summable (wt (shy ε).energy β) from h).congr fun S => shy_wt S
  set A := ∑' S : Finset ι, if i ∈ S then ∏ j ∈ S, wt ε β j else 0 with hA
  set B := ∑' S : Finset ι, if i ∈ S then 0 else ∏ j ∈ S, wt ε β j with hB
  have pos : ∀ S : Finset ι, 0 ≤ ∏ j ∈ S, wt ε β j := fun S => Finset.prod_nonneg fun j _ => (wt_pos ε β j).le
  have sA : Summable fun S : Finset ι => if i ∈ S then ∏ j ∈ S, wt ε β j else 0 := Summable.of_nonneg_of_le (fun S => by split_ifs; exacts [pos S, le_rfl]) (fun S => by split_ifs; exacts [le_rfl, pos S]) hs
  have sB : Summable fun S : Finset ι => if i ∈ S then 0 else ∏ j ∈ S, wt ε β j := Summable.of_nonneg_of_le (fun S => by split_ifs; exacts [le_rfl, pos S]) (fun S => by split_ifs; exacts [pos S, le_rfl]) hs
  have hsum : A + B = Z := by
    rw [hA, hB, ← sA.tsum_add sB, hZ, part]
    refine tsum_congr fun S => ?_
    rw [shy_wt]; split_ifs <;> simp
  have hAB : A = wt ε β i * B := by
    rw [hA, hB, ← tsum_mul_left]
    let f : {S : Finset ι // i ∉ S} ≃ {S : Finset ι // i ∈ S} :=
      { toFun := fun S => ⟨insert i S.1, Finset.mem_insert_self _ _⟩
        invFun := fun S => ⟨S.1.erase i, Finset.notMem_erase _ _⟩
        left_inv := fun S => Subtype.ext (Finset.erase_insert S.2)
        right_inv := fun S => Subtype.ext (Finset.insert_erase S.2) }
    have e1 : ∑' S : Finset ι, (if i ∈ S then ∏ j ∈ S, wt ε β j else 0) = ∑' S : {S : Finset ι // i ∈ S}, ∏ j ∈ S.1, wt ε β j := by
      refine Eq.trans ?_ (tsum_subtype {S : Finset ι | i ∈ S} fun S => ∏ j ∈ S, wt ε β j).symm
      exact tsum_congr fun S => by by_cases hS : i ∈ S <;> simp [hS, indicator]
    have e2 : ∑' S : Finset ι, wt ε β i * (if i ∈ S then 0 else ∏ j ∈ S, wt ε β j) = ∑' S : {S : Finset ι // i ∉ S}, wt ε β i * ∏ j ∈ S.1, wt ε β j := by
      refine Eq.trans ?_ (tsum_subtype {S : Finset ι | i ∉ S} fun S => wt ε β i * ∏ j ∈ S, wt ε β j).symm
      refine tsum_congr fun S => ?_
      by_cases hS : i ∈ S <;> simp [hS, indicator]
    rw [e1, e2, ← f.tsum_eq]
    exact tsum_congr fun S => Finset.prod_insert S.2
  have wp := wt_pos ε β i
  have hB0 : B = Z / (1 + wt ε β i) := by rw [eq_div_iff (by positivity), ← hsum, hAB]; ring
  have e3 : filled β h i = A / Z := by
    rw [filled, hA, ← tsum_div_const]
    refine tsum_congr fun S => ?_
    rw [w]; split_ifs <;> simp
  have ex : Real.exp (β * ε i) = (wt ε β i)⁻¹ := by rw [wt, ← Real.exp_neg, neg_neg]
  rw [e3, hAB, hB0, RH.RadiationEntropy.fermi, ex]
  field_simp

/-- **The primes under exclusion**: the sum is `ζ(β)/ζ(2β)`. -/
theorem primes_shy (hβ : 1 < β) : (shy fun p : Nat.Primes => Real.log (p : ℕ)).Bounded β ∧
    ((part (shy fun p : Nat.Primes => Real.log (p : ℕ)).energy β : ℝ) : ℂ) = riemannZeta β / riemannZeta (2 * β) := by
  have b0 : 0 < β := by linarith
  have hw : ∀ p : Nat.Primes, wt (fun p : Nat.Primes => Real.log (p : ℕ)) β p = ((p : ℕ) : ℝ) ^ (-β) := fun p => by
    rw [wt, Real.rpow_def_of_pos (by exact_mod_cast p.2.pos)]; congr 1; ring
  have hb : (shy fun p : Nat.Primes => Real.log (p : ℕ)).Bounded β := by
    rw [shy_bounded]
    refine (((primes_one_quantum b0).1 ((primes_warm β).1.2 hβ))).congr fun p => (hw p).symm
  refine ⟨hb, ?_⟩
  have hc : ∀ p : Nat.Primes, ((((p : ℕ) : ℝ) ^ (-β) : ℝ) : ℂ) = ((p : ℕ) : ℂ) ^ (-(β : ℂ)) := fun p => by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl
  have h1 : HasProd (fun p : Nat.Primes => (1 : ℂ) + ((p : ℕ) : ℂ) ^ (-(β : ℂ))) ((part (shy fun p : Nat.Primes => Real.log (p : ℕ)).energy β : ℝ) : ℂ) := by
    have := (shy_part hb).map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
    refine this.congr_fun fun p => ?_
    show _ = ((1 + wt (fun p : Nat.Primes => Real.log (p : ℕ)) β p : ℝ) : ℂ)
    rw [hw, Complex.ofReal_add, hc, Complex.ofReal_one]
  have h2 := riemannZeta_eulerProduct_hasProd (s := 2 * (β : ℂ)) (by simp; linarith)
  have h3 := riemannZeta_eulerProduct_hasProd (s := (β : ℂ)) (by simpa using hβ)
  have h4 := h1.mul h2
  have ne : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-(β : ℂ))‖ < 1 := fun p => by
    rw [← hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have h5 : (fun p : Nat.Primes => ((1 : ℂ) + ((p : ℕ) : ℂ) ^ (-(β : ℂ))) * (1 - ((p : ℕ) : ℂ) ^ (-(2 * (β : ℂ))))⁻¹) = fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-(β : ℂ)))⁻¹ := by
    funext p
    have p0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    have e : ((p : ℕ) : ℂ) ^ (-(2 * (β : ℂ))) = (((p : ℕ) : ℂ) ^ (-(β : ℂ))) ^ 2 := by rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    have l := ne p
    rw [e]
    set x := ((p : ℕ) : ℂ) ^ (-(β : ℂ))
    have a1 : 1 - x ≠ 0 := fun h => by rw [← sub_eq_zero.1 h, norm_one] at l; exact lt_irrefl _ l
    have a2 : 1 + x ≠ 0 := fun h => by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at l; exact lt_irrefl _ l
    have a3 : 1 - x ^ 2 ≠ 0 := by rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; exact mul_ne_zero a1 a2
    field_simp; ring
  rw [h5] at h4
  have hz : riemannZeta (2 * (β : ℂ)) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  rw [eq_div_iff hz]
  exact h4.unique h3

end RH.Pauli

#print axioms RH.Pauli.shy_filled
#print axioms RH.Pauli.primes_shy
