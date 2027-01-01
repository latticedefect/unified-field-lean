import Vendor.Whole.Jan01.ClosedSums.Closed
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Nov17.YmGapNewer.SliceGaussLaw
import Vendor.Whole.Nov17.YmGapNewer.CenterSymmetry
import OpenaiYm.YM.Gauge.Lie
import YmGapWick.SpecialUnitary

/-!
# Which quarks a closed slice of the Yang–Mills lattice can hold

On a slice of the lattice, closed in every direction of space, a state is a function of the links (`Leaf G a n`), and `repaint` is the gauge transformation. With quarks at the places a state is not unchanged by it. Of what it does under the centre of the group, the turns `z = ω·1`, only
one number for each place is left: `k x`, the quarks at `x` less the antiquarks, for `SU(N)` modulo `N`. `Carries z ω k f` says that `f` turns so.

* **`colour_charge`**: with `ω` a primitive `N`-th root of one, there is a continuous state, not zero, with the charges `k` exactly when `N` divides their sum.
* **`su_colour`**: for `SU(N)`, `N = n + 1`, with its own centre: no hypothesis.
* **`lone_quark`**: so for `N ≥ 2` a state with one quark and nothing else is zero. A quark and an antiquark at any two places, or `N` quarks anywhere, have a state.

**What it teaches.** Gauss's law of the colours and the law of the field equation (`field_iff`) are one theorem, `current_iff`, read with two groups of charges: the real numbers there, `ℤ/N` here. The current is how many strings of colour run along each link, and a string that starts on a quark has to
end somewhere. The singlets of `YangMills.SliceGaussLaw.transfer_gaugeAverage` have no quark anywhere.

**Triviality check.** One way: a turn by `z` at all places at once moves no link, because `z` passes through it. The other way is not formal: the state is built from a current with values in `ℤ/N`, which `current_iff` gives. Known physics ('t Hooft's `N`-ality on a torus).
What is not here: the colour itself, that the state is a singlet of the whole group and not only of its centre; the cost of a string.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClosedSums

open Finset YM YM.Lattice YM.Wilson YM.Slice
open scoped Classical

variable {G : Gauge} {n : Side} (a : Axis)

/-- The state `f` has the charges `k` under the turns by powers of `z = ω·1`. -/
def Carries (z : G.El) (ω : ℂ) (k : Row a n → ℤ) (f : Leaf G a n → ℂ) : Prop :=
  ∀ (m : Row a n → ℤ) (X : Leaf G a n), f (repaint a X fun x => z ^ m x) = ω ^ (∑ x, m x * k x) * f X

/-- `G` as the tree's gauge group. -/
def asGroup (G : Gauge) : YangMills.GaugeGroup := ⟨G.n, G.imageGroup, G.closed_imageGroup, G.lie, fun _ => Iff.rfl⟩

theorem scalar_zpow {z : G.El} {ω : ℂ} (hz : z.val.val = ω • (1 : Matrix (Fin (G.n + 1)) (Fin (G.n + 1)) ℂ)) (m : ℤ) : (z ^ m).val.val = ω ^ m • (1 : Matrix (Fin (G.n + 1)) (Fin (G.n + 1)) ℂ) :=
  YangMills.IsScalar.zpow (g := asGroup G) (z := z) (ω := ω) hz m

theorem scalar_central {z : G.El} {ω : ℂ} (hz : z.val.val = ω • (1 : Matrix (Fin (G.n + 1)) (Fin (G.n + 1)) ℂ)) (h : G.El) : z * h = h * z :=
  YangMills.IsScalar.central (g := asGroup G) (z := z) (ω := ω) hz h

/-- The links of a slice join all its places. -/
theorem slice_joined (x y : Row a n) : Joined (fun p : Tile a n => p.1) (fun p => forward a p.1 p.2) Set.univ x y := by
  let H : AddSubgroup (Row a n) :=
    { carrier := {h | ∀ x, Joined (fun p : Tile a n => p.1) (fun p => forward a p.1 p.2) Set.univ x (x + h)}
      zero_mem' := fun x => by rw [add_zero]; exact .refl x
      add_mem' := fun {h k} hh hk x => by rw [← add_assoc]; exact (hh x).trans _ _ _ (hk _)
      neg_mem' := fun {h} hh x => by have := hh (x + -h); rw [neg_add_cancel_right] at this; exact this.symm }
  have one : ∀ i : Flat a, (Pi.single i 1 : Row a n) ∈ H := fun i x => joined_arrow (src := fun p : Tile a n => p.1) (tgt := fun p => forward a p.1 p.2) (e := (x, i)) (Set.mem_univ _)
  have all : ∀ h : Row a n, h ∈ H := fun h => by
    rw [← univ_sum_single h]
    refine sum_mem fun i _ => ?_
    have : (Pi.single i (h i) : Row a n) = (h i).val • Pi.single i 1 := by
      rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [this]; exact nsmul_mem (one i) _
  have := all (y - x) x
  rwa [add_sub_cancel] at this

/-- **A closed slice holds the charges `k` exactly when `N` divides their sum.** -/
theorem colour_charge {z : G.El} {ω : ℂ} {N : ℕ} (hN : N ≠ 0) (hz : z.val.val = ω • (1 : Matrix (Fin (G.n + 1)) (Fin (G.n + 1)) ℂ)) (hω : IsPrimitiveRoot ω N) (k : Row a n → ℤ) :
    (∃ f : Leaf G a n → ℂ, Continuous f ∧ f ≠ 0 ∧ Carries a z ω k f) ↔ (N : ℤ) ∣ ∑ x, k x := by
  constructor
  · rintro ⟨f, -, h0, hf⟩
    obtain ⟨X, hX⟩ := Function.ne_iff.1 h0
    have h := hf (fun _ => 1) X
    have e : repaint a X (fun _ => z ^ (1 : ℤ)) = X := funext fun p => by
      show z ^ (1 : ℤ) * X p * (z ^ (1 : ℤ))⁻¹ = X p
      rw [zpow_one, scalar_central hz, mul_inv_cancel_right]
    simp only [one_mul] at h
    rw [e] at h
    exact (hω.zpow_eq_one_iff_dvd _).1 (mul_right_cancel₀ hX (by rw [one_mul]; exact h.symm))
  · intro h
    have : NeZero N := ⟨hN⟩
    obtain ⟨j, -, hj⟩ := (current_iff (src := fun p : Tile a n => p.1) (tgt := fun p => forward a p.1 p.2) (on := Set.univ) fun x => (k x : ZMod N)).2
      ((balanced_iff_sum (slice_joined a) _).2 (by rw [← Int.cast_sum]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h))
    let f : Leaf G a n → ℂ := fun X => ∏ p, ((X p).val.val 0 0) ^ (j p).val
    have w0 : ω ≠ 0 := hω.ne_zero hN
    refine ⟨f, ?_, fun h => ?_, fun m X => ?_⟩
    · refine continuous_finsetProd _ fun p _ => Continuous.pow ?_ _
      exact ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply p))).matrix_elem 0 0)
    · have := congrFun h 1
      simp [f] at this
    · have link : ∀ p : Tile a n, ((repaint a X fun x => z ^ m x) p).val.val 0 0 = ω ^ (m p.1 - m (forward a p.1 p.2)) * (X p).val.val 0 0 := fun p => by
        have e : (repaint a X fun x => z ^ m x) p = z ^ (m p.1 - m (forward a p.1 p.2)) * X p := by
          show z ^ m p.1 * X p * (z ^ m (forward a p.1 p.2))⁻¹ = _
          have c : Commute z (X p) := scalar_central hz (X p)
          rw [mul_assoc, ← zpow_neg, ← (c.zpow_left (-m (forward a p.1 p.2))).eq, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
        rw [e]
        show ((z ^ (m p.1 - m (forward a p.1 p.2))).val.val * (X p).val.val) 0 0 = _
        rw [scalar_zpow hz, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      show ∏ p, _ = _ * ∏ p, _
      simp only [link, mul_pow, prod_mul_distrib]
      congr 1
      have e1 : ∀ p : Tile a n, (ω ^ (m p.1 - m (forward a p.1 p.2))) ^ (j p).val = ω ^ ((m p.1 - m (forward a p.1 p.2)) * ((j p).val : ℤ)) := fun p => by rw [zpow_mul, zpow_natCast]
      simp only [e1]
      have e2 : ∀ g : Tile a n → ℤ, ∏ p, ω ^ g p = ω ^ ∑ p, g p := fun g => by
        induction (univ : Finset (Tile a n)) using Finset.induction_on with
        | empty => simp
        | insert p s hp ih => rw [prod_insert hp, sum_insert hp, zpow_add₀ w0, ih]
      rw [e2, ← sum_mul_div (src := fun p : Tile a n => p.1) (tgt := fun p => forward a p.1 p.2) m fun p => ((j p).val : ℤ)]
      have e3 : (N : ℤ) ∣ ∑ x, m x * div (fun p : Tile a n => p.1) (fun p => forward a p.1 p.2) (fun p => ((j p).val : ℤ)) x - ∑ x, m x * k x := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [sub_eq_zero]
        refine sum_congr rfl fun x _ => ?_
        congr 1
        rw [← congrFun hj x]
        simp only [div]
        push_cast
        refine sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
      have e4 := (hω.zpow_eq_one_iff_dvd _).2 e3
      rw [zpow_sub₀ w0, div_eq_one_iff_eq (zpow_ne_zero _ w0)] at e4
      exact e4

/-- **One quark alone has no state on a closed slice.** -/
theorem lone_quark {z : G.El} {ω : ℂ} {N : ℕ} (hN : 2 ≤ N) (hz : z.val.val = ω • (1 : Matrix (Fin (G.n + 1)) (Fin (G.n + 1)) ℂ)) (hω : IsPrimitiveRoot ω N) (x : Row a n) {f : Leaf G a n → ℂ} (hc : Continuous f)
    (hf : Carries a z ω (Pi.single x 1) f) : f = 0 := by
  by_contra h0
  have h := (colour_charge a (by omega) hz hω _).1 ⟨f, hc, h0, hf⟩
  rw [sum_pi_single' x (1 : ℤ), if_pos (mem_univ x)] at h
  have := Int.le_of_dvd one_pos h
  omega

theorem turnBy_unitary (n : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω (n + 1)) : ω • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  have h1 : ‖ω‖ = 1 := hω.norm'_eq_one n.succ_ne_zero
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  simp

/-- The turn by `ω` as an element of `SU(n + 1)`. -/
def turnBy (n : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω (n + 1)) : (YangMills.SpecialUnitary.suGauge n).El :=
  ⟨⟨ω • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), turnBy_unitary n hω⟩,
    (YangMills.SpecialUnitary.mem_suSubgroup n _).2 (by rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; exact hω.pow_eq_one)⟩

/-- **A closed slice of the `SU(N)` lattice holds the quarks `k` exactly when `N` divides their number**, antiquarks counted negative. -/
theorem su_colour (m : ℕ) (k : Row a n → ℤ) :
    (∃ f : Leaf (YangMills.SpecialUnitary.suGauge m) a n → ℂ, Continuous f ∧ f ≠ 0 ∧ Carries a (turnBy m (Complex.isPrimitiveRoot_exp (m + 1) m.succ_ne_zero)) (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ))) k f) ↔
      ((m + 1 : ℕ) : ℤ) ∣ ∑ x, k x :=
  colour_charge a m.succ_ne_zero rfl (Complex.isPrimitiveRoot_exp (m + 1) m.succ_ne_zero) k

end RH.ClosedSums
