import Vendor.Whole.Dec14.HeckeLeeYang.HeckeLeeYang
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Lee–Yang for rotors coupled by a Hecke operator

A rotor with `D = m + 2` components is a unit vector `s ∈ S^{D-1}`. A ferromagnet of rotors on a finite set `V` has
couplings `J x y = J y x ≥ 0`, a field `h x ∈ ℂ^D` at each site, and the partition function
`rotorZ J h = ∫ exp (½ ∑_{x ≠ y} J x y (s x · s y) + ∑ x, h x · s x)` over the uniform measure of the spheres.

Two statements about every such ferromagnet are named here, as hypotheses:

* `LeeYangRotors`: in a field along one direction, `h x = z c_x e` with `c_x ≥ 0`, every zero in `z` is purely imaginary;
* `RotorDecay`: in a uniform field `z` with `Re z > 0`, the second derivatives of `log rotorZ` in the fields at `x` and `y`
  decay exponentially in the distance of `x` and `y`, at a rate that depends only on `D`, a bound on the row sums of `J`,
  and `z`.

The exchange fluxes `m i · B i j` of a Hecke operator (`RH.HeckeLeeYang.flux`) are symmetric and nonnegative, so both apply
to the classes of a genus:

* `hecke_rotor_zeros`: from `LeeYangRotors`, the zeros are purely imaginary for every number of components;
* `flux_row_le`: the row sums of `β · flux` are at most `β N` when the weights are at most `1` and the rows of `B` sum to at
  most `N`;
* `hecke_rotor_decay`: from `RotorDecay`, one rate serves every genus with rows at most `N`, whatever its number of classes.

Why it is here: `RH.HeckeLeeYang.leeYang_circle` is the Lee–Yang theorem of a Hecke operator for Ising spins, one component;
these are its statements for spins with two components or more, `D = 4` being spins in `SU(2)`.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MeasureTheory RH.HeckeLeeYang

/-! ## Rotors on a finite set -/

/-- A spin with `m + 2` components: a point of the unit sphere of `ℝ^{m+2}`. -/
abbrev Rotor (m : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1

/-- The uniform probability measure on the sphere. -/
noncomputable def rotorMeasure (m : ℕ) : Measure (Rotor m) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere

/-- The components of a spin, as complex numbers. -/
noncomputable def spin {m : ℕ} (s : Rotor m) : Fin (m + 2) → ℂ :=
  fun j => ((s : EuclideanSpace ℝ (Fin (m + 2))) j : ℂ)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The partition function of rotors on `V` with couplings `J` and complex fields `h`. -/
noncomputable def rotorZ {m : ℕ} (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) : ℂ :=
  ∫ s : V → Rotor m, Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * (spin (s x) ⬝ᵥ spin (s y))) + ∑ x, h x ⬝ᵥ spin (s x))
      ∂(Measure.pi fun _ => rotorMeasure m)

/-- The derivative of `log rotorZ` in the component `i` of the field at `x`. -/
noncomputable def dlogZ {m : ℕ} (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) (x : V) (i : Fin (m + 2)) : ℂ :=
  logDeriv (fun w : ℂ => rotorZ J fun v k => h v k + w * if v = x ∧ k = i then 1 else 0) 0

/-- The second derivative of `log rotorZ` in the component `i` of the field at `x` and the component `j` of the field at
`y`: the truncated correlation of `s x i` and `s y j`. -/
noncomputable def ddlogZ {m : ℕ} (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) (x : V) (i : Fin (m + 2)) (y : V)
    (j : Fin (m + 2)) : ℂ :=
  deriv (fun t : ℂ => dlogZ J (fun v k => h v k + t * if v = y ∧ k = j then 1 else 0) x i) 0

/-! ## The two named statements -/

/-- For every number of components `m + 2`, every finite set, symmetric couplings `J ≥ 0`, weights `c ≥ 0` and unit vector
`e`: a zero `z` of the partition function in the field `z c_x e` has `Re z = 0`. It is the hypothesis of
`hecke_rotor_zeros`. -/
def LeeYangRotors : Prop :=
  ∀ (m : ℕ) (V : Type) [Fintype V] [DecidableEq V] (J : V → V → ℝ), (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) →
    ∀ c : V → ℝ, (∀ x, 0 ≤ c x) → ∀ e : EuclideanSpace ℝ (Fin (m + 2)), ‖e‖ = 1 → ∀ z : ℂ,
      rotorZ J (fun x j => z * c x * ((e j : ℝ) : ℂ)) = 0 → z.re = 0

/-- For every number of components `m + 2`, bound `K` and compact set `C` of fields with positive real part there are
`A, μ > 0` such that every ferromagnet with row sums at most `K`, in the uniform field `z ∈ C` along the first component,
has `‖ddlogZ‖ ≤ A e^{-μ d}` for every integer `d` up to the distance of `x` and `y` in the graph of the nonzero couplings.
It is the hypothesis of `hecke_rotor_decay`. -/
def RotorDecay : Prop :=
  ∀ (m : ℕ) (K : ℝ) (C : Set ℂ), IsCompact C → C ⊆ {z | 0 < z.re} →
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (J : V → V → ℝ), (∀ x y, J x y = J y x) →
      (∀ x y, 0 ≤ J x y) → (∀ x, ∑ y ∈ Finset.univ.erase x, J x y ≤ K) → ∀ z ∈ C, ∀ (x y : V) (i j : Fin (m + 2)) (d : ℕ),
        (d : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < J x y).edist x y →
          ‖ddlogZ J (fun _ k => if k = 0 then z else 0) x i y j‖ ≤ A * Real.exp (-μ * d)

/-! ## The classes of a genus -/

/-- **Rotors on the classes, coupled by a Hecke operator**: from `LeeYangRotors`, for every reciprocal gluing `B ≥ 0`, every
`β ≥ 0` and every number of components, the zeros in the uniform field `z e` are purely imaginary. It is
`RH.HeckeLeeYang.leeYang_circle` with spins of two components or more in place of Ising spins. -/
theorem hecke_rotor_zeros (H : LeeYangRotors) {n : ℕ} {w : Fin n → ℝ} {B : Fin n → Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hB : ∀ i j, 0 ≤ B i j) (hrec : ∀ i j, w i * B i j = w j * B j i) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    {e : EuclideanSpace ℝ (Fin (m + 2))} (he : ‖e‖ = 1) {z : ℂ}
    (h0 : rotorZ (fun i j => β * flux w B i j) (fun _ j => z * ((e j : ℝ) : ℂ)) = 0) : z.re = 0 := by
  refine H m (Fin n) _ (fun i j => by rw [flux_symm hrec i j]) (fun i j => mul_nonneg hβ (flux_nonneg hw hB i j))
    (fun _ => 1) (fun _ => zero_le_one) e he z ?_
  simpa using h0

/-- The row sums of `β · flux w B` off the diagonal are at most `β N` when `0 ≤ w ≤ 1` and the rows of `B ≥ 0` sum to at most
`N`. It bounds the couplings of a Hecke operator by its degree alone, for `hecke_rotor_decay`. -/
theorem flux_row_le {n : ℕ} {w : Fin n → ℝ} {B : Fin n → Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hB : ∀ i j, 0 ≤ B i j) {N : ℝ} (hN : ∀ i, ∑ j, B i j ≤ N) {β : ℝ} (hβ : 0 ≤ β) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, β * flux w B i j ≤ β * N := by
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc ∑ j ∈ Finset.univ.erase i, flux w B i j
      ≤ ∑ j, flux w B i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => flux_nonneg hw hB i j
    _ = w i * ∑ j, B i j := by simp only [flux, Finset.mul_sum]
    _ ≤ 1 * ∑ j, B i j := mul_le_mul_of_nonneg_right (hw1 i) (Finset.sum_nonneg fun j _ => hB i j)
    _ ≤ N := by rw [one_mul]; exact hN i

/-- **One decay rate for every genus**: from `RotorDecay`, for `m + 2` components, `β ≥ 0`, a degree `N` and a field `z` with
`Re z > 0` there are `A, μ > 0` such that for every number of classes `n`, weights `0 ≤ w ≤ 1` and reciprocal gluing `B ≥ 0`
with rows at most `N`, the truncated correlations of the rotors on the classes are at most `A e^{-μ d}` at distance `d` in
the graph of the operator. The constants do not depend on the number of classes, so not on the level. -/
theorem hecke_rotor_decay (H : RotorDecay) (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) (N : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (n : ℕ) (w : Fin n → ℝ) (B : Fin n → Fin n → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      (∀ i j, 0 ≤ B i j) → (∀ i j, w i * B i j = w j * B j i) → (∀ i, ∑ j, B i j ≤ N) →
        ∀ (x y : Fin n) (i j : Fin (m + 2)) (d : ℕ),
          (d : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < β * flux w B x y).edist x y →
            ‖ddlogZ (fun x y => β * flux w B x y) (fun _ k => if k = 0 then z else 0) x i y j‖ ≤
              A * Real.exp (-μ * d) := by
  obtain ⟨A, μ, hA, hμ, h⟩ := H m (β * N) {z} isCompact_singleton (by simpa using hz)
  exact ⟨A, μ, hA, hμ, fun n w B hw hw1 hB hrec hN x y i j d hd =>
    h (Fin n) _ (fun i j => by rw [flux_symm hrec i j]) (fun i j => mul_nonneg hβ (flux_nonneg hw hB i j))
      (flux_row_le hw hw1 hB hN hβ) z rfl x y i j d hd⟩

end RH.RotorLeeYang
