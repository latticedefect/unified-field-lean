import Vendor.Whole.Dec14.HeckeLeeYang.HeckeLeeYang
import Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Challenge
import Vendor.Whole.Dec23.RotorLeeYang.RotorDecayProof
import Mathlib

/-!
# The rotor theorems on the paper's own statements

* The hypotheses `RH.RotorLeeYang.LeeYangRotors` and `RotorDecay` are the paper's `Challenge.Thm_1_1_b` and `Challenge.Cor_1_5_c`
  at `Type`, by `Iff.rfl`.
* `paper_1_1_b`, `paper_1_5_c`: this folder's `leeYangRotors` and `rotorDecay` prove the paper's two statements.
* `hecke_rotor`, `hecke_rotor_decay`: from the paper's two statements, the zeros and the decay for rotors coupled by the exchange
  fluxes of a Hecke operator; the decay takes a bound on the row sums of the fluxes.

Why it is here: it joins the paper's statement file to the statements this folder proves on the record's objects.
-/
-- PORT: the rescued files repeated the definitions and statements of `LeeYang/Challenge.lean`; they are imported here instead.

open MvPolynomial MeasureTheory Filter Topology

example : Challenge.Thm_1_1_b.{0} ↔ RH.RotorLeeYang.LeeYangRotors := Iff.rfl
example : Challenge.Cor_1_5_c.{0} ↔ RH.RotorLeeYang.RotorDecay := Iff.rfl
theorem paper_1_1_b : Challenge.Thm_1_1_b.{0} := RH.RotorLeeYang.leeYangRotors
theorem paper_1_5_c : Challenge.Cor_1_5_c.{0} := RH.RotorLeeYang.rotorDecay
#print axioms paper_1_1_b
#print axioms paper_1_5_c

open RH.HeckeLeeYang

/-- Rotors with any number of components on the classes of a genus, coupled by a Hecke operator. -/
theorem hecke_rotor (H : Challenge.Thm_1_1_b.{0}) {n : ℕ} {m : Fin n → ℝ} {B : Fin n → Fin n → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hB : ∀ i j, 0 ≤ B i j) (hrec : ∀ i j, m i * B i j = m j * B j i) {β : ℝ} (hβ : 0 ≤ β)
    (D : ℕ) (e : EuclideanSpace ℝ (Fin (D + 2))) (he : ‖e‖ = 1) (z : ℂ)
    (h0 : Challenge.Z (fun i j => β * flux m B i j) (fun _ j => z * ((1 : ℝ) : ℂ) * ((e j : ℝ) : ℂ)) = 0) : z.re = 0 :=
  H D (Fin n) _ (fun i j => by rw [flux_symm hrec i j]) (fun i j => mul_nonneg hβ (flux_nonneg hm hB i j))
    (fun _ => 1) (fun _ => zero_le_one) e he z h0

/-- The decay rate depends on the number of components, the bound on the row sums and the field, not on the level. -/
theorem hecke_rotor_decay (H : Challenge.Cor_1_5_c.{0}) (D : ℕ) (K : ℝ) (z : ℂ) (hz : 0 < z.re) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (n : ℕ) (m : Fin n → ℝ) (B : Fin n → Fin n → ℝ), (∀ i, 0 ≤ m i) →
      (∀ i j, 0 ≤ B i j) → (∀ i j, m i * B i j = m j * B j i) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, flux m B i j ≤ K) → ∀ (x y : Fin n) (i j : Fin (D + 2)) (d : ℕ),
        (d : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < flux m B x y).edist x y →
          ‖Challenge.ddlogZ (flux m B) (fun _ k => if k = 0 then z else 0) x i y j‖ ≤ A * Real.exp (-μ * d) := by
  obtain ⟨A, μ, hA, hμ, h⟩ := H D K {z} isCompact_singleton (by simpa using hz)
  exact ⟨A, μ, hA, hμ, fun n m B hm hB hrec hK x y i j d hd =>
    h (Fin n) (flux m B) (flux_symm hrec) (flux_nonneg hm hB) hK z rfl x y i j d hd⟩

#print axioms hecke_rotor
#print axioms hecke_rotor_decay
