import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.YCount

/-!
# Prop. 2 (c6), part 1: the local factors `u_P` on a fibre

Lichtman, p. 6: "For even `e` the factor `η_P(s + c_P)^e = 1` on nonzero inputs. Since `(Q, h) = 1`, the condition `(C, h) = 1`
excludes one residue of `s` at each `P ∣ h`. When both character factors occur at `P` … at a shared zero the exponents add and the
point stays excluded."

* **`uLocal_mul`**: `u_P(C₁, S₁) · u_P(C₂, S₂) = u_P(C₁ ∪ C₂, S₁ ∆ S₂)` for `Sᵢ ⊆ Cᵢ` (off the punctures `η² = 1`): the
  exponents at a shared residue add, modulo 2.
* **`uLocal_punct`**, **`uLocal_char_pow`**: a puncture, and `η_P(x − a)^e` (`e ≥ 1`), as local factors.
* **`isCoprime_iff_primes`**: `(f, h) = 1 ⟺` no prime of `h` divides `f`.
* **`rootMod`**, **`resid`**: a chosen `c_P` with `A c_P^p ≡ g (mod P)`, and the residue `a_P = −c_P mod P`.
* **`mu_fib_local`**: on a fibre, `μ(g + As^p) = ε Π_{P ∣ D, P ∤ A} η_P(s − a_P)^{e_P}`, `|ε| ≤ 1`.
* **`isCoprime_fib_iff`**, **`coprime_indicator`**: `(g + As^p, h) = 1 ⟺ P ∤ s − a_P` at every prime `P ∣ h`, as a product of
  punctures.
* **`sum_natDegree_primeDivisors_le`**: `Σ_{P ∣ D} deg P ≤ deg D`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid

namespace RH.TwinEveryDegree

open RH.TwinPrime (polyMoebius)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem quadChar_eq_zero_iff {P y : F[X]} : quadChar P y = 0 ↔ P ∣ y := by
  unfold quadChar
  split_ifs with h1 h2 <;> simp [h1]

theorem quadChar_sq_of_not_dvd {P y : F[X]} (hy : ¬ P ∣ y) : quadChar P y ^ 2 = 1 := by
  unfold quadChar
  rw [if_neg hy]
  split_ifs <;> norm_num

theorem uLocal_empty (P x : F[X]) : uLocal P ∅ ∅ x = 1 := by
  unfold uLocal; simp

/-- **The product rule**: `u_P(C₁, S₁) · u_P(C₂, S₂) = u_P(C₁ ∪ C₂, S₁ ∆ S₂)`. -/
theorem uLocal_mul {P : F[X]} {C₁ S₁ C₂ S₂ : Finset F[X]} (hS₁ : S₁ ⊆ C₁) (hS₂ : S₂ ⊆ C₂) (x : F[X]) :
    uLocal P C₁ S₁ x * uLocal P C₂ S₂ x = uLocal P (C₁ ∪ C₂) (symmDiff S₁ S₂) x := by
  classical
  unfold uLocal
  by_cases h1 : ∃ a ∈ C₁, P ∣ x - a
  · obtain ⟨a, ha, hd⟩ := h1
    rw [if_pos ⟨a, ha, hd⟩, zero_mul, if_pos ⟨a, mem_union_left _ ha, hd⟩]
  by_cases h2 : ∃ a ∈ C₂, P ∣ x - a
  · obtain ⟨a, ha, hd⟩ := h2
    rw [if_pos (show ∃ a ∈ C₂, P ∣ x - a from ⟨a, ha, hd⟩), mul_zero,
      if_pos (show ∃ a ∈ C₁ ∪ C₂, P ∣ x - a from ⟨a, mem_union_right _ ha, hd⟩)]
  have h12 : ¬ ∃ a ∈ C₁ ∪ C₂, P ∣ x - a := by
    rintro ⟨a, ha, hd⟩
    rcases mem_union.1 ha with h | h
    · exact h1 ⟨a, h, hd⟩
    · exact h2 ⟨a, h, hd⟩
  rw [if_neg h1, if_neg h2, if_neg h12]
  have hsq : ∀ a ∈ S₁ ∩ S₂, quadChar P (x - a) ^ 2 = 1 := fun a ha =>
    quadChar_sq_of_not_dvd fun hd => h1 ⟨a, hS₁ (mem_inter.1 ha).1, hd⟩
  have e1 : ∏ a ∈ S₁, quadChar P (x - a) =
      (∏ a ∈ S₁ \ S₂, quadChar P (x - a)) * ∏ a ∈ S₁ ∩ S₂, quadChar P (x - a) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S₁ S₂), Finset.sdiff_union_inter]
  have e2 : ∏ a ∈ S₂, quadChar P (x - a) =
      (∏ a ∈ S₂ \ S₁, quadChar P (x - a)) * ∏ a ∈ S₁ ∩ S₂, quadChar P (x - a) := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter S₂ S₁), Finset.sdiff_union_inter]
  have e3 : ∏ a ∈ symmDiff S₁ S₂, quadChar P (x - a) =
      (∏ a ∈ S₁ \ S₂, quadChar P (x - a)) * ∏ a ∈ S₂ \ S₁, quadChar P (x - a) := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.prod_union disjoint_sdiff_sdiff]
  have e4 : (∏ a ∈ S₁ ∩ S₂, quadChar P (x - a)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one hsq
  rw [e1, e2, e3]
  linear_combination ((∏ a ∈ S₁ \ S₂, quadChar P (x - a)) * ∏ a ∈ S₂ \ S₁, quadChar P (x - a)) * e4

open Classical in
theorem uLocal_punct (P a x : F[X]) : uLocal P {a} ∅ x = if P ∣ x - a then 0 else 1 := by
  unfold uLocal
  by_cases hd : P ∣ x - a
  · rw [if_pos ⟨a, mem_singleton_self a, hd⟩, if_pos hd]
  · rw [if_neg (by simpa using hd), if_neg hd, prod_empty]

open Classical in
theorem uLocal_char_pow (P a x : F[X]) {e : ℕ} (he : 1 ≤ e) :
    quadChar P (x - a) ^ e = uLocal P {a} (if Odd e then {a} else ∅) x := by
  unfold uLocal
  by_cases hd : P ∣ x - a
  · rw [if_pos ⟨a, mem_singleton_self a, hd⟩, quadChar_eq_zero_iff.2 hd, zero_pow (by omega)]
  · rw [if_neg (by simpa using hd)]
    have hv : quadChar P (x - a) = 1 ∨ quadChar P (x - a) = -1 := by
      rcases quadChar_trich P (x - a) with h | h | h
      · exact absurd (quadChar_eq_zero_iff.1 h) hd
      · exact Or.inl h
      · exact Or.inr h
    split_ifs with ho
    · rw [prod_singleton]
      rcases hv with h | h <;> rw [h]
      · exact one_pow _
      · exact ho.neg_one_pow
    · rw [prod_empty]
      rcases hv with h | h <;> rw [h]
      · exact one_pow _
      · exact (Nat.not_odd_iff_even.1 ho).neg_one_pow

/-- **`(f, h) = 1` exactly when no prime of `h` divides `f`.** -/
theorem isCoprime_iff_primes {f h : F[X]} (hh : h ≠ 0) :
    IsCoprime f h ↔ ∀ P ∈ primeDivisors h, ¬ P ∣ f := by
  constructor
  · intro hc P hP hPf
    obtain ⟨-, hPi⟩ := monic_irreducible_of_mem_primeDivisors hP
    have hPh : P ∣ h := dvd_of_mem_normalizedFactors (mem_primeDivisors.1 hP)
    exact hPi.not_isUnit (isCoprime_self.1 ((hc.of_isCoprime_of_dvd_left hPf).of_isCoprime_of_dvd_right hPh))
  · intro H
    rw [eq_C_mul_prod_nf hh, Finset.prod_multiset_count]
    refine IsCoprime.mul_right ?_ (IsCoprime.prod_right fun P hP => ?_)
    · exact ⟨0, C (leadingCoeff h)⁻¹, by
        rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hh), C_1]⟩
    · obtain ⟨-, hPi⟩ := monic_irreducible_of_mem_primeDivisors (h := h) hP
      exact ((Irreducible.coprime_iff_not_dvd hPi).2 (H P hP)).symm.pow_right

/-- `Σ_{P ∣ D} deg P ≤ deg D`, also at `D = 0`. -/
theorem sum_natDeg_primes_le (D : F[X]) :
    ∑ P ∈ primeDivisors D, P.natDegree ≤ D.natDegree := by
  by_cases hD : D = 0
  · subst hD; simp [primeDivisors]
  · exact sum_natDegree_primeDivisors_le hD

theorem prod_map_filter_nf (D : F[X]) (p : F[X] → Prop) [DecidablePred p] (f : F[X] → ℝ) :
    (((normalizedFactors D).filter p).map f).prod =
      ∏ P ∈ (primeDivisors D).filter p, f P ^ (normalizedFactors D).count P := by
  rw [Finset.prod_multiset_map_count, Multiset.toFinset_filter]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [Multiset.count_filter_of_pos (Finset.mem_filter.1 hP).2]

/-! ## The chosen `p`-th roots and residues -/

open Classical in
/-- A chosen `c_P` with `A c_P^p ≡ g (mod P)`, at the monic irreducible `P ∤ A`. -/
def rootMod (A g P : F[X]) : F[X] :=
  if hP : P.Monic ∧ Irreducible P ∧ ¬ P ∣ A then
    Classical.choose (exists_pth_root_mod hP.1 hP.2.1 hP.2.2 g) else 0

theorem rootMod_spec {A g P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPA : ¬ P ∣ A) :
    P ∣ A * rootMod A g P ^ ringChar F - g := by
  classical
  unfold rootMod
  rw [dif_pos ⟨hPm, hPi, hPA⟩]
  exact Classical.choose_spec (exists_pth_root_mod hPm hPi hPA g)

/-- The residue `a_P = −c_P mod P`: `η_P(s + c_P) = η_P(s − a_P)`. -/
def resid (A g P : F[X]) : F[X] := (-rootMod A g P) %ₘ P

theorem resid_congr (A g P s : F[X]) : P ∣ (s + rootMod A g P) - (s - resid A g P) := by
  unfold resid
  refine ⟨-((-rootMod A g P) /ₘ P), ?_⟩
  have := modByMonic_add_div (-rootMod A g P) P
  linear_combination this

theorem natDegree_resid_lt {A g P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) :
    (resid A g P).natDegree < P.natDegree :=
  natDegree_modByMonic_lt _ hPm fun h => hPi.not_isUnit (h ▸ isUnit_one)

open Classical in
/-- **Pellet on a fibre, at the residues**: `μ(g + As^p) = ε Π_{P ∣ D, P ∤ A} η_P(s − a_P)^{e_P}`. -/
theorem mu_fib_local (hF : ringChar F ≠ 2) {g A : F[X]} (hg : g.Monic) (hm : 1 ≤ g.natDegree) (hA : A.Monic)
    (hgA : IsCoprime g A) :
    ∃ ε : ℝ, |ε| ≤ 1 ∧ ∀ s : F[X], (A * s ^ ringChar F).degree < g.degree →
      (polyMoebius (g + A * s ^ ringChar F) : ℝ) = ε *
        ∏ P ∈ (primeDivisors (A * derivative g - g * derivative A)).filter (fun P => ¬ P ∣ A),
          quadChar P (s - resid A g P) ^ (normalizedFactors (A * derivative g - g * derivative A)).count P := by
  obtain ⟨ε, hε, hμ⟩ := pellet_fib hF hg hm hA hgA (rootMod A g) (fun P hP hPA =>
    rootMod_spec (monic_of_mem_nf hP) (irreducible_of_normalized_factor P hP) hPA)
  refine ⟨ε, hε, fun s hs => ?_⟩
  rw [hμ s hs, prod_map_filter_nf]
  congr 1
  refine Finset.prod_congr rfl fun P hP => ?_
  obtain ⟨hPm, hPi⟩ := monic_irreducible_of_mem_primeDivisors (Finset.mem_filter.1 hP).1
  rw [quadChar_congr hPm hPi (resid_congr A g P s)]

/-- **The coprimality condition at the residues**: for `(A, h) = 1`,
`(g + As^p, h) = 1 ⟺ P ∤ s − a_P` at every prime `P ∣ h`. -/
theorem isCoprime_fib_iff {g A h : F[X]} (hh : h ≠ 0) (hAh : IsCoprime A h) (s : F[X]) :
    IsCoprime (g + A * s ^ ringChar F) h ↔ ∀ P ∈ primeDivisors h, ¬ P ∣ s - resid A g P := by
  rw [isCoprime_iff_primes hh]
  refine forall₂_congr fun P hP => ?_
  obtain ⟨hPm, hPi⟩ := monic_irreducible_of_mem_primeDivisors hP
  have hPh : P ∣ h := dvd_of_mem_normalizedFactors (mem_primeDivisors.1 hP)
  have hPA : ¬ P ∣ A := fun hPA =>
    hPi.not_isUnit (isCoprime_self.1 ((hAh.of_isCoprime_of_dvd_left hPA).of_isCoprime_of_dvd_right hPh))
  rw [dvd_fib_iff hPi hPA (rootMod_spec hPm hPi hPA) s]
  have hc := resid_congr A g P s
  constructor
  · intro h1 h2; exact h1 (by have := dvd_add hc h2; rwa [sub_add_cancel] at this)
  · intro h1 h2; exact h1 (by have := dvd_sub h2 hc; rwa [sub_sub_cancel] at this)

open Classical in
/-- `[(f, h) = 1] · X = Π_{P ∣ h} [P ∤ s − a_P] · X`. -/
theorem coprime_indicator {f h s : F[X]} (a : F[X] → F[X]) (H : Finset F[X])
    (hiff : IsCoprime f h ↔ ∀ P ∈ H, ¬ P ∣ s - a P) (X : ℝ) :
    (if IsCoprime f h then X else 0) = (∏ P ∈ H, if P ∣ s - a P then (0 : ℝ) else 1) * X := by
  by_cases hc : IsCoprime f h
  · rw [if_pos hc, Finset.prod_eq_one fun P hP => if_neg (hiff.1 hc P hP), one_mul]
  · rw [if_neg hc]
    have : ∃ P ∈ H, P ∣ s - a P := by
      by_contra hn; push Not at hn; exact hc (hiff.2 hn)
    obtain ⟨P, hP, hd⟩ := this
    rw [Finset.prod_eq_zero (f := fun P => if P ∣ s - a P then (0 : ℝ) else 1) hP (if_pos hd), zero_mul]

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.uLocal_mul
#print axioms RH.TwinEveryDegree.isCoprime_iff_primes
#print axioms RH.TwinEveryDegree.mu_fib_local
#print axioms RH.TwinEveryDegree.isCoprime_fib_iff
#print axioms RH.TwinEveryDegree.sum_natDeg_primes_le
