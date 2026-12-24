import Vendor.Whole.Dec23.RotorLeeYang.RotorDecayProof
import Vendor.Whole.Dec23.QueensKerr.IcosianLevels

/-!
# Rotors on the classes of any half-step family

`RH.RotorLeeYang.leeYangRotors` and `RH.RotorLeeYang.rotorDecay` hold for every ferromagnet of rotors with any number
`m + 2 ≥ 2` of components on any finite set. The couplings `β · mass i · count i j` of a half-step family
(`YangMills.HalfStepFamily`) are symmetric by Eichler's balance and nonnegative, so both apply to its classes, with no bound
of Ramanujan:

* `family_rotor_zeros`: in a field along one direction, every zero of the partition function is purely imaginary;
* `family_rotor_decay`: with the masses scaled by a bound `M`, the row sums of the couplings are at most `β (q + 1)`, so one
  rate of decay of the truncated correlations serves every family of degree `q + 1`, whatever its classes;
* `icosian_rotor_zeros`, `icosian_rotor_decay`: the same on the classes of every icosian level
  (`RH.QueensKerr.IcoLevel.family`, `q = 9`), one rate for all levels at once.

`RH.RotorLeeYang.hecke_rotor_zeros'` and `hecke_rotor_decay'` state these on `Fin n` with flux weights `w`, the decay one
with `w ≤ 1`; here they are on the families themselves.
-/

set_option autoImplicit false

namespace RH.IcosianStitch

open RH.RotorLeeYang YangMills

/-- **Lee–Yang for rotors on the classes of a half-step family**: for couplings `β · mass i · count i j` with `β ≥ 0`, every
number of components and a unit direction `e`, a zero `z` of the partition function in the field `z e` has `Re z = 0`. It
joins `RH.RotorLeeYang.leeYangRotors` to `YangMills.HalfStepFamily`. -/
theorem family_rotor_zeros {ι : Type} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) (e : EuclideanSpace ℝ (Fin (m + 2))) (he : ‖e‖ = 1) (z : ℂ)
    (h0 : rotorZ (fun i j => β * (F.mass i * F.count i j)) (fun _ k => z * ((e k : ℝ) : ℂ)) = 0) : z.re = 0 := by
  refine leeYangRotors m ι _ (fun i j => by rw [F.balance i j])
    (fun i j => mul_nonneg hβ (mul_nonneg (F.mass_pos i).le (Nat.cast_nonneg _))) (fun _ => 1)
    (fun _ => zero_le_one) e he z ?_
  simpa using h0

/-- **One decay rate for every half-step family of a given degree**: for `m + 2` components, `β ≥ 0`, a degree `q + 1` and a
field `z` with `Re z > 0` there are `A, μ > 0` such that for every family `F` with that `q` and every bound `M` on its masses,
the truncated correlations of the rotors with couplings `β · (mass i / M) · count i j` are at most `A e^{−μ d}` at distance
`d` in the graph of the couplings. The constants do not depend on the family. It joins `RH.RotorLeeYang.rotorDecay` to
`YangMills.HalfStepFamily`. -/
theorem family_rotor_decay (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) (q : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι), F.q = q →
      ∀ M : ℝ, (∀ i, F.mass i ≤ M) → ∀ (x y : ι) (i j : Fin (m + 2)) (d : ℕ),
        (d : ℕ∞) ≤ (SimpleGraph.fromRel fun a b => 0 < β * (F.mass a / M * F.count a b)).edist x y →
          ‖ddlogZ (fun a b => β * (F.mass a / M * F.count a b)) (fun _ k => if k = 0 then z else 0) x i y j‖ ≤
            A * Real.exp (-μ * d) := by
  obtain ⟨A, μ, hA, hμ, h⟩ := rotorDecay m (β * ((q : ℝ) + 1)) {z} isCompact_singleton (by simpa using hz)
  refine ⟨A, μ, hA, hμ, fun ι _ _ F hq M hM x y i j d hd => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le (F.mass_pos x) (hM x)
  have hw : ∀ a b, 0 ≤ F.mass a / M * F.count a b := fun a b =>
    mul_nonneg (div_nonneg (F.mass_pos a).le hM0.le) (Nat.cast_nonneg _)
  refine h ι _ (fun a b => ?_) (fun a b => mul_nonneg hβ (hw a b)) (fun a => ?_) z rfl x y i j d hd
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, F.balance a b]
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    calc ∑ b ∈ Finset.univ.erase a, F.mass a / M * F.count a b
        ≤ ∑ b, F.mass a / M * F.count a b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun b _ _ => hw a b
      _ = F.mass a / M * ((q : ℝ) + 1) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← hq]
          exact_mod_cast F.ward a
      _ ≤ 1 * ((q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right ((div_le_one hM0).2 (hM a)) (by positivity)
      _ = (q : ℝ) + 1 := one_mul _

/-- **Lee–Yang for rotors on the icosian classes of every level**: `family_rotor_zeros` on `RH.QueensKerr.IcoLevel.family`. -/
theorem icosian_rotor_zeros {R : Type} [CommRing R] [Finite R] (L : RH.QueensKerr.IcoLevel R) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) (e : EuclideanSpace ℝ (Fin (m + 2))) (he : ‖e‖ = 1) (z : ℂ)
    (h0 : rotorZ (fun i j => β * (L.family.mass i * L.family.count i j)) (fun _ k => z * ((e k : ℝ) : ℂ)) = 0) :
    z.re = 0 :=
  family_rotor_zeros L.family hβ m e he z h0

/-- **One decay rate for the rotors on every icosian level at once**: the constants `A, μ` of `family_rotor_decay` at `q = 9`
serve the classes of every level `R`, with the masses scaled by any bound `M`. -/
theorem icosian_rotor_decay (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) {z : ℂ} (hz : 0 < z.re) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (R : Type) [CommRing R] [Finite R] (L : RH.QueensKerr.IcoLevel R) (M : ℝ),
      (∀ i, L.family.mass i ≤ M) → ∀ (x y : L.steps.Cls) (i j : Fin (m + 2)) (d : ℕ),
        (d : ℕ∞) ≤ (SimpleGraph.fromRel fun a b => 0 < β * (L.family.mass a / M * L.family.count a b)).edist x y →
          ‖ddlogZ (fun a b => β * (L.family.mass a / M * L.family.count a b)) (fun _ k => if k = 0 then z else 0)
              x i y j‖ ≤ A * Real.exp (-μ * d) := by
  obtain ⟨A, μ, hA, hμ, h⟩ := family_rotor_decay m hβ 9 hz
  exact ⟨A, μ, hA, hμ, fun R _ _ L M hM x y i j d hd =>
    h L.steps.Cls L.family (RH.QueensKerr.IcoLevel.family_q L) M hM x y i j d hd⟩

end RH.IcosianStitch
