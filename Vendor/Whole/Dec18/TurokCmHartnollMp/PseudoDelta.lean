import Lib.GaloisRep.Pseudocharacter.FibreSum
import Lib.GaloisRep.Pseudocharacter.SemisimpleReps
import Vendor.Dec12.GluedGenus
import Definitions.Def_U64_Rank16Defs
import Vendor.Whole.Dec18.TurokCmHartnollMp.EtaExpansion

/-!
# ρ_Δ from pseudocharacters: a limit of traces is a trace

A trace function on words of a group that satisfies every polynomial identity among traces is the trace of a
semisimple representation. That is the Procesi–Taylor theorem, proved in grh-compact as `exists_rep_of_pseudo`. This
file uses it as a route to Deligne's `ρ_Δ` that needs no transfer.

* **Limits** (`eval_eq_zero_of_limit`, `exists_rep_of_trace_limit`): every identity among traces passes to a pointwise
  limit of traces. So a continuous limit of traces of `n`-dimensional representations is the trace of a continuous
  semisimple one (with `IsTraceNondeg.continuous_of_trace`).
* **The door** (`deligneDelta_of_trace_limit`): suppose continuous `ρᵢ : Gal(ℚ̄/ℚ) → GL₂(ℚ̄_ℓ)` have traces tending
  everywhere to a continuous `T` with `T(Frob_p) = τ(p)` outside a finite set. Then `RH.Rank16Holonomy.DeligneDelta ℓ`.
* **The first term at 691** (`first_approximation`, `diagPow`): the Eisenstein block `ρ₀ = diag(1, χ¹¹)`, `χ` the
  record's 691-adic cyclotomic character, is continuous. At every Frobenius element over `p ≠ 691` its trace is `1 + p¹¹`,
  within 691-adic distance `1/691` of `τ(p)` (Ramanujan's congruence for the record's `τ`, `RH.EtaExpansion.hram`).

What the door still needs is the rest of the sequence: representations whose traces approximate `τ` to every 691-adic
order, on the whole Galois group.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PseudoDelta

open Filter Topology

/-! ## 1. A limit of traces satisfies every trace identity, so it is a trace -/

section Limit

variable {G K n : Type} [Group G] [Field K] [Fintype n] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

/-- **Every polynomial identity among traces passes to a limit of traces.** If `B` vanishes on the traces of every
representation, and the traces of `ρᵢ` tend to `T` at every element, then `B` vanishes on `T`. -/
theorem eval_eq_zero_of_limit {ι : Type} {l : Filter ι} [l.NeBot] (ρs : ι → G →* GL n K) (T : G → K)
    (hlim : ∀ g, Tendsto (fun i => (ρs i g).1.trace) l (𝓝 (T g))) (B : MvPolynomial G K)
    (hB : ∀ x : G →* GL n K, MvPolynomial.eval (fun g => (x g).1.trace) B = 0) : MvPolynomial.eval T B = 0 := by
  have hc : Tendsto (fun i => MvPolynomial.eval (fun g => (ρs i g).1.trace) B) l (𝓝 (MvPolynomial.eval T B)) :=
    ((MvPolynomial.continuous_eval B).tendsto T).comp (tendsto_pi_nhds.2 hlim)
  have h0 : (fun i => MvPolynomial.eval (fun g => (ρs i g).1.trace) B) = fun _ => 0 :=
    funext fun i => hB (ρs i)
  rw [h0] at hc
  exact tendsto_nhds_unique hc tendsto_const_nhds

variable [IsAlgClosed K] [CharZero K] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A continuous limit of traces is the trace of a continuous semisimple representation** (grh-compact's
`exists_rep_of_pseudo`, Taylor–Procesi, with `IsTraceNondeg.continuous_of_trace`). -/
theorem exists_rep_of_trace_limit {ι : Type} {l : Filter ι} [l.NeBot] (ρs : ι → G →* GL n K) (T : G → K)
    (hlim : ∀ g, Tendsto (fun i => (ρs i g).1.trace) l (𝓝 (T g))) (hT : Continuous T) :
    ∃ r : G →* GL n K, Continuous r ∧ IsTraceNondeg r ∧ ∀ g, (r g).1.trace = T g := by
  obtain ⟨r, hn, ht⟩ := exists_rep_of_pseudo (n := n) (T := T) fun B hB => eval_eq_zero_of_limit ρs T hlim B hB
  refine ⟨r, hn.continuous_of_trace ?_, hn, ht⟩
  have : (fun x => (r x).1.trace) = T := funext ht
  rw [this]
  exact hT

end Limit

/-! ## 3. The door to `DeligneDelta` -/

/-- **`ρ_Δ` from a limit of traces.** If continuous representations `ρᵢ : Gal(ℚ̄/ℚ) → GL₂(ℚ̄_ℓ)` have traces tending
everywhere to a continuous `T`, and `T(Frob_p) = τ(p)` at every Frobenius element over every prime outside a finite
set, then Deligne's `ρ_Δ` exists (`RH.Rank16Holonomy.DeligneDelta ℓ`). -/
theorem deligneDelta_of_trace_limit {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} {l : Filter ι} [l.NeBot]
    (ρs : ι → Field.absoluteGaloisGroup ℚ →* GL (Fin 2) (PadicAlgCl ℓ)) (T : Field.absoluteGaloisGroup ℚ → PadicAlgCl ℓ)
    (hlim : ∀ g, Tendsto (fun i => (ρs i g).1.trace) l (𝓝 (T g))) (hT : Continuous T) (S : Finset ℕ)
    (hF : ∀ p, p.Prime → p ∉ S → ∀ σ, RH.GluedGenus.IsFrobeniusAt σ p →
      T σ = algebraMap ℚ (PadicAlgCl ℓ) (RH.Rank16Holonomy.tau p)) :
    RH.Rank16Holonomy.DeligneDelta ℓ := by
  obtain ⟨r, hc, -, ht⟩ := exists_rep_of_trace_limit ρs T hlim hT
  unfold RH.Rank16Holonomy.DeligneDelta
  have e : (instDecidableEqFin 2 : DecidableEq (Fin 2)) = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rw [e]
  exact ⟨r, S, Units.continuous_val.comp hc, fun p hp hS σ hσ => (ht σ).trans (hF p hp hS σ hσ)⟩


/-! ## 4. The first approximation at 691: the Eisenstein block -/

section First

variable {G K : Type} [Group G] [Field K]

/-- `diag(1, uᵏ)` as a unit. -/
def diagPow (k : ℕ) : Kˣ →* GL (Fin 2) K where
  toFun u := ⟨Matrix.diagonal fun i => if i = 0 then 1 else (u : K) ^ k,
    Matrix.diagonal fun i => if i = 0 then 1 else ((u⁻¹ : Kˣ) : K) ^ k,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      split_ifs
      · simp
      · rw [← mul_pow, Units.mul_inv, one_pow],
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      split_ifs
      · simp
      · rw [← mul_pow, Units.inv_mul, one_pow]⟩
  map_one' := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' u v := by
    ext i j
    simp only [Units.val_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    funext m
    split_ifs
    · simp
    · rw [mul_pow]

theorem trace_diagPow (k : ℕ) (u : Kˣ) : (diagPow k u).1.trace = 1 + (u : K) ^ k := by
  show (Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : K) else (u : K) ^ k).trace = _
  rw [Matrix.trace_diagonal, Fin.sum_univ_two]
  simp

end First

/-- **The Eisenstein block is the first approximation of `ρ_Δ` at 691.** The continuous representation
`ρ₀ = diag(1, χ¹¹)` of `Gal(ℚ̄/ℚ)` (`χ` the record's 691-adic cyclotomic character) has, at every Frobenius element over
every prime `p ≠ 691`, trace `1 + p¹¹`, within 691-adic distance `1/691` of `τ(p)` (Ramanujan's congruence for the
record's `τ`, `RH.EtaExpansion.hram`). -/
theorem first_approximation : ∃ ρ₀ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) (PadicAlgCl 691),
    Continuous (fun σ => (ρ₀ σ).1) ∧ ∀ p, p.Prime → p ≠ 691 → ∀ σ, RH.GluedGenus.IsFrobeniusAt σ p →
      (ρ₀ σ).1.trace = 1 + (p : PadicAlgCl 691) ^ 11 ∧
      ‖(ρ₀ σ).1.trace - algebraMap ℚ (PadicAlgCl 691) (RH.Rank16Holonomy.tau p)‖ ≤ (691 : ℝ)⁻¹ := by
  obtain ⟨χ, hc, hF⟩ := RH.Rank16Holonomy.cyclotomicAt_vendored 691
  refine ⟨(diagPow 11).comp χ, ?_, fun p hp hp691 σ hσ => ?_⟩
  · have : (fun σ => ((diagPow 11).comp χ σ).1) = fun σ =>
        Matrix.diagonal fun i : Fin 2 => if i = 0 then (1 : PadicAlgCl 691) else (χ σ : PadicAlgCl 691) ^ 11 := rfl
    rw [this]
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    split_ifs
    · exact continuous_const
    · exact hc.pow 11
  · have htr : ((diagPow 11).comp χ σ).1.trace = 1 + (p : PadicAlgCl 691) ^ 11 := by
      rw [MonoidHom.comp_apply, trace_diagPow, hF p hp hp691 σ hσ]
    refine ⟨htr, ?_⟩
    rw [htr]
    obtain ⟨c, hcd⟩ := RH.EtaExpansion.hram p hp
    have hz : (1 : PadicAlgCl 691) + (p : PadicAlgCl 691) ^ 11 -
        algebraMap ℚ (PadicAlgCl 691) (RH.Rank16Holonomy.tau p) =
        (((691 * c : ℤ) : ℚ_[691]) : PadicAlgCl 691) := by
      have : (1 : ℤ) + (p : ℤ) ^ 11 - RH.Rank16Holonomy.tau p = 691 * c := hcd
      have hcast := congrArg (fun z : ℤ => ((z : ℚ_[691]) : PadicAlgCl 691)) this
      simp only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_pow, Int.cast_natCast] at hcast
      rw [← hcast]
      simp
    rw [hz, PadicAlgCl.norm_extends]
    have h1 := (Padic.norm_int_le_pow_iff_dvd (p := 691) (691 * c) 1).2 (by simp)
    simpa using h1

end RH.PseudoDelta
