import Vendor.Whole.Jan01.PowerFreeValues.Statement

/-!
# What OpenAI's power-free values give

On `RH.PowerFreeValues.AllDegrees` (`Statement.lean`):
* `quartic_squarefree`: for every irreducible quartic `f ∈ ℤ[X]` with `ρ_f(p²) < p²` at every prime, the `n ≤ X` with `f(n)` squarefree
  number `c X + o(X)` with `c > 0`: the squarefree-values conjecture for quartics.
* `infinite_of_density` (no hypothesis): a positive density of `k`-free values gives infinitely many `n` with `f(n)` `k`-free;
  `powerFree_succ` (no hypothesis): `k`-free is `(k + 1)`-free.
* `powerFree_infinite`: so for every irreducible `f` of degree `k ≥ 4` with no local obstruction at `k − 2`, `f(n)` is
  `(k − 1)`-power-free for infinitely many `n` (the kind of statement Erdős asked for, here under the stronger local condition at `k − 2`).

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PowerFreeValues

open OAI.QuarticPowerFree Filter Asymptotics

theorem quartic_squarefree (H : AllDegrees) (f : Polynomial ℤ) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (h4 : f.natDegree = 4) (hloc : LocallyAdmissible f 2) : DensityStatement f 2 := by
  have := H f hirr (by omega) (by rw [h4]; exact hloc)
  rwa [h4] at this

theorem powerFree_succ {k : ℕ} {a : ℤ} (h : PowerFree k a) : PowerFree (k + 1) a := fun p hp hd =>
  h p hp (dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) hd)

theorem infinite_of_density {f : Polynomial ℤ} {k : ℕ} (h : DensityStatement f k) :
    Set.Infinite {n : ℕ | PowerFree k (f.eval (n : ℤ))} := by
  classical
  intro hfin
  obtain ⟨-, hc, hO⟩ := h
  set c := densityConstant f k
  set M : ℝ := (hfin.toFinset.card : ℝ)
  have hbound : ∀ X : ℝ, (count f k X : ℝ) ≤ M := by
    intro X
    have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => PowerFree k (f.eval (n : ℤ))) ⊆ hfin.toFinset := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Set.Finite.mem_toFinset]
      exact hn.2
    have := Finset.card_le_card hsub
    unfold count
    show _ ≤ (hfin.toFinset.card : ℝ)
    exact_mod_cast this
  have hev := hO.def (half_pos hc)
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 hev
  set X := max X0 (max 1 (2 * M / c + 1))
  have hX := hX0 X (le_max_left _ _)
  have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX2 : 2 * M / c + 1 ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
  have hXpos : (0 : ℝ) < X := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hXpos] at hX
  have h1 : c * X - M ≤ |(count f k X : ℝ) - c * X| := by
    calc c * X - M ≤ c * X - (count f k X : ℝ) := by linarith [hbound X]
      _ ≤ |c * X - (count f k X : ℝ)| := le_abs_self _
      _ = |(count f k X : ℝ) - c * X| := abs_sub_comm _ _
  have h2 : c * X ≤ 2 * M := by nlinarith
  have h3 : X ≤ 2 * M / c := by rw [le_div_iff₀ hc]; linarith
  linarith

theorem powerFree_infinite (H : AllDegrees) (f : Polynomial ℤ) (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (h4 : 4 ≤ f.natDegree) (hloc : LocallyAdmissible f (f.natDegree - 2)) :
    Set.Infinite {n : ℕ | PowerFree (f.natDegree - 1) (f.eval (n : ℤ))} := by
  have hk : f.natDegree - 1 = (f.natDegree - 2) + 1 := by omega
  refine (infinite_of_density (H f hirr h4 hloc)).mono fun n hn => ?_
  rw [hk]; exact powerFree_succ hn

end RH.PowerFreeValues

#print axioms RH.PowerFreeValues.quartic_squarefree
#print axioms RH.PowerFreeValues.infinite_of_density
#print axioms RH.PowerFreeValues.powerFree_infinite
