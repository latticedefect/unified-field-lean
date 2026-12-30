import Vendor.Whole.Dec29.DimensionVelocity.Classes10
import Vendor.Whole.Dec29.GLnGalois.Delta
import Vendor.Whole.Dec13.PhaseIndependence.DeltaAngles

/-!
# Lehmer's conjecture as a statement about designs: `τ(n) = 0` exactly when the shell `S_n` of `E₈` is a spherical 11-design

Tom, 2026-12-29: "Lehmer as designs".

A shell of `E₈` is a spherical 7-design, and its first departure from round is Ramanujan's `τ` (joins 345, 359, 392). In the tree's
moment form (`RH.GluedGenus.IsDesign`: for every `k ≤ t` and every `u ∈ ℚ⁸`, `Σ (x·u)^k` is the round sphere's value):

* **`e8Shell_isDesign_eleven`**: if `τ(n) = 0`, the shell `S_n` is an 11-design. Degrees 2, 4, 6 carry no cusp form, degree 8 carries `τ(n)`,
  degree 10 carries only `n τ(n)` (no cusp form of weight 14), and odd degrees vanish.
* **`e8Shell_not_isDesign_eight`**: if `τ(n) ≠ 0`, it is not an 8-design (the defect along `e₁` is `−(3/2) τ(n)`, `e8_defect_eq_tau_all`).
* **`e8Shell_isDesign_iff`**, **`e8Shell_isDesign_eleven_iff`**: `S_n` is an 8-design `⟺` an 11-design `⟺ τ(n) = 0`. No shell is a design of
  strength 8, 9 or 10 without being one of strength 11.
* **`lehmerTau_iff_no_design`**, **`lehmerTau_iff_no_design_eleven`**: Lehmer's conjecture at the primes (`RH.PhaseIndependence.LehmerTau`) holds
  exactly when no prime shell of `E₈` is a spherical 8-design, or 11-design.

**How.** A power sum is a sum over words: `Σ_{S_n} (y·u)^k = Σ_{f : Fin k → Fin 8} (∏ u_{f(j)}) · msum(cnt f)` (`shell_dot_pow`). When every
monomial sum of degree `k` is `λ · ∏(αᵢ − 1)!!` (`msum_round_of_tau`, from `classValK_closed`, `classVal_closed`, `prodg_eqK`), the same words
evaluate a reference product measure on `ℚ⁸`, eleven rational nodes per axis with the one-variable moments `(j − 1)!!` (`moment1`), whose power
sums are `(k − 1)!! (u·u)^{k/2}` by induction on the dimension (`Bsum_pow`). The constants are the sphere's (`sphereMoment_eq`).

Used by name: `msum_eq_classVal2/4/6/10`, `classVal2/4/6/10_closed`, `prodg_eq2/4/6/10`, `parity_cases10`, `gq`, `gq_odd` (`ClassesLow`, `Classes10`);
`msum_closed`, `rnd`, `tauQ`, `tauQ_eq`, `tauQ_hecke` (`Ramanujan.lean`); `cls`, `rep`, `sorted_even`, `msum_perm`, `msum_mixed`, `cntP_eq_zero_iff`
(`RH.LisiTriality`); `defect8_eq_zero_of_isDesign`, `e8Shell`, `e8Shell_card`, `halve_injective_vendored` (`RH.E8Anisotropy`, `RH.GluedGenus`);
`e8_defect_eq_tau_all` (`DefectAll`); `RH.GLnGalois.tau_cast`; `RH.PhaseIndependence.LehmerTau`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace RH.DimensionVelocity

open Finset RH.GluedGenus RH.E8Anisotropy RH.LisiTriality

/-! ## 1. Power sums as sums over words -/

/-- How many letters of the word `f` are `i`. -/
def cnt {k : ℕ} (f : Fin k → Fin 8) (i : Fin 8) : ℕ := #{j | f j = i}

theorem cnt_deg {k : ℕ} (f : Fin k → Fin 8) : ∑ i, cnt f i = k := by
  simp only [cnt]
  rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
  simp

theorem cnt_le {k : ℕ} (f : Fin k → Fin 8) (i : Fin 8) : cnt f i ≤ k := by
  calc cnt f i ≤ #(univ : Finset (Fin k)) := Finset.card_filter_le _ _
    _ = k := by simp

theorem prod_word {R : Type*} [CommMonoid R] {k : ℕ} (f : Fin k → Fin 8) (y : Fin 8 → R) :
    ∏ j, y (f j) = ∏ i, y i ^ cnt f i := by
  have h := Finset.prod_fiberwise' (univ : Finset (Fin k)) f (fun i => y i)
  simp only [Finset.prod_const] at h
  exact h.symm

theorem dot_pow_words {R : Type*} [CommRing R] (k : ℕ) (x u : Fin 8 → R) :
    (∑ i, x i * u i) ^ k = ∑ f : Fin k → Fin 8, (∏ j, u (f j)) * ∏ i, x i ^ cnt f i := by
  rw [show (∑ i, x i * u i) ^ k = ∏ _j : Fin k, ∑ i, x i * u i from (Fin.prod_const k _).symm, Fintype.prod_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, prod_word f x]
  ring

/-- **A power sum over a shell is a sum over words.** -/
theorem shell_dot_pow (n k : ℕ) (u : Fin 8 → ℚ) :
    ∑ y ∈ e8ShellDbl n, (∑ i, (y i : ℚ) * u i) ^ k = ∑ f : Fin k → Fin 8, (∏ j, u (f j)) * (msum n (cnt f) : ℚ) := by
  simp_rw [dot_pow_words]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, msum]
  push_cast
  simp [mono]

/-! ## 2. The reference product: eleven rational nodes per axis -/

/-- Weights on the nodes `−5, …, 5` with the one-variable moments `(j − 1)!!` up to degree 11. -/
def wq (t : ℤ) : ℚ :=
  if t = 0 then 359 / 900 else if t = 1 ∨ t = -1 then 697 / 2880 else if t = 2 ∨ t = -2 then 17 / 315
  else if t = 3 ∨ t = -3 then 179 / 40320 else if t = 4 ∨ t = -4 then 1 / 7560 else if t = 5 ∨ t = -5 then 1 / 604800 else 0

theorem Icc_five : Finset.Icc (-5 : ℤ) 5 = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} := by decide

/-- **The one-variable moments are `(j − 1)!!`** for `j ≤ 11`. -/
theorem moment1 (j : ℕ) (hj : j ≤ 11) : ∑ t ∈ Finset.Icc (-5 : ℤ) 5, wq t * (t : ℚ) ^ j = gq j := by
  rw [Icc_five]
  interval_cases j <;> simp [wq, gq] <;> norm_num

/-- The reference sum on `ℚ^d`: the product of the one-variable rule on each axis. -/
def Bsum : (d : ℕ) → ((Fin d → ℚ) → ℚ) → ℚ
  | 0, F => F Fin.elim0
  | d + 1, F => ∑ t ∈ Finset.Icc (-5 : ℤ) 5, wq t * Bsum d (fun x => F (Fin.cons (t : ℚ) x))

theorem Bsum_sum : ∀ (d : ℕ) {ι : Type} (s : Finset ι) (c : ι → ℚ) (F : ι → (Fin d → ℚ) → ℚ),
    Bsum d (fun x => ∑ i ∈ s, c i * F i x) = ∑ i ∈ s, c i * Bsum d (F i)
  | 0, _, s, c, F => rfl
  | d + 1, _, s, c, F => by
    simp only [Bsum]
    rw [Finset.sum_congr rfl fun t _ => by rw [Bsum_sum d s c (fun i x => F i (Fin.cons (t : ℚ) x))]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring

theorem Bsum_mul (d : ℕ) (c : ℚ) (F : (Fin d → ℚ) → ℚ) : Bsum d (fun x => c * F x) = c * Bsum d F := by
  simpa using Bsum_sum d ({()} : Finset Unit) (fun _ => c) (fun _ => F)

/-- **The reference sum of a product is the product of the one-variable sums.** -/
theorem Bsum_prod : ∀ (d : ℕ) (f : Fin d → ℚ → ℚ),
    Bsum d (fun x => ∏ i, f i (x i)) = ∏ i, ∑ t ∈ Finset.Icc (-5 : ℤ) 5, wq t * f i t
  | 0, f => by simp [Bsum]
  | d + 1, f => by
    simp only [Bsum, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_congr rfl fun t _ => by rw [Bsum_mul, Bsum_prod d (fun i => f i.succ)]]
    rw [Finset.sum_mul]
    exact sum_congr rfl fun t _ => by ring

theorem Bsum_mono (α : Fin 8 → ℕ) (hα : ∀ i, α i ≤ 11) : Bsum 8 (fun x => ∏ i, x i ^ α i) = ∏ i, gq (α i) := by
  rw [Bsum_prod 8 (fun i t => t ^ α i)]
  exact prod_congr rfl fun i _ => moment1 (α i) (hα i)

/-- **The power sums of the reference product are the round ones**: `Σ (x·u)^k = (k − 1)!! (u·u)^{k/2}` for `k ≤ 11`, by induction on the
dimension. -/
theorem Bsum_pow : ∀ (d k : ℕ), k ≤ 11 → ∀ u : Fin d → ℚ,
    Bsum d (fun x => (∑ i, x i * u i) ^ k) = gq k * (∑ i, u i ^ 2) ^ (k / 2)
  | 0, k, hk, u => by
    simp only [Bsum, Finset.univ_eq_empty, Finset.sum_empty]
    interval_cases k <;> simp [gq]
  | d + 1, k, hk, u => by
    simp only [Bsum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have key : ∀ t : ℤ, Bsum d (fun x => ((t : ℚ) * u 0 + ∑ i : Fin d, x i * u i.succ) ^ k) =
        ∑ j ∈ range (k + 1), (t : ℚ) ^ j * (u 0 ^ j * (k.choose j : ℚ) *
          (gq (k - j) * (∑ i : Fin d, u i.succ ^ 2) ^ ((k - j) / 2))) := by
      intro t
      have e : (fun x : Fin d → ℚ => ((t : ℚ) * u 0 + ∑ i : Fin d, x i * u i.succ) ^ k) =
          fun x => ∑ j ∈ range (k + 1), (((t : ℚ) * u 0) ^ j * (k.choose j : ℚ)) * (∑ i : Fin d, x i * u i.succ) ^ (k - j) := by
        funext x
        rw [add_pow]
        exact sum_congr rfl fun j _ => by ring
      rw [e, Bsum_sum d (range (k + 1)) _ (fun j x => (∑ i : Fin d, x i * u i.succ) ^ (k - j))]
      refine sum_congr rfl fun j hj => ?_
      rw [Bsum_pow d (k - j) (by omega) (fun i : Fin d => u i.succ)]
      ring
    rw [Finset.sum_congr rfl fun t _ => by rw [key t]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hm : ∀ j ∈ range (k + 1), ∑ t ∈ Finset.Icc (-5 : ℤ) 5, wq t * ((t : ℚ) ^ j * (u 0 ^ j * (k.choose j : ℚ) *
        (gq (k - j) * (∑ i : Fin d, u i.succ ^ 2) ^ ((k - j) / 2)))) =
        gq j * (u 0 ^ j * (k.choose j : ℚ) * (gq (k - j) * (∑ i : Fin d, u i.succ ^ 2) ^ ((k - j) / 2))) := by
      intro j hj
      rw [← moment1 j (by simp at hj; omega), Finset.sum_mul]
      exact sum_congr rfl fun t _ => by ring
    rw [Finset.sum_congr rfl hm]
    generalize ∑ i : Fin d, u i.succ ^ 2 = U
    interval_cases k <;> simp [Finset.sum_range_succ, gq, Nat.choose] <;> ring

theorem Bsum_dot_pow (k : ℕ) (u : Fin 8 → ℚ) :
    Bsum 8 (fun x => (∑ i, x i * u i) ^ k) = ∑ f : Fin k → Fin 8, (∏ j, u (f j)) * Bsum 8 (fun x => ∏ i, x i ^ cnt f i) := by
  simp_rw [dot_pow_words]
  exact Bsum_sum 8 univ _ _

/-! ## 3. The degree-8 classes, as products -/

/-- `Π (αᵢ − 1)!!` on the degree-8 representatives of `RH.LisiTriality`. -/
def gtab8 : Fin 7 → ℚ := ![105, 15, 9, 3, 1, 0, 0]

theorem prodg_eq8 (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 8) : ∏ i, gq (α i) = gtab8 (cls α) := by
  by_cases he : ∀ k, α k % 2 = 0
  · set β := α ∘ Tuple.sort α with hβ
    have hm : Monotone β := Tuple.monotone_sort α
    have hbs : ∑ k, β k = 8 := by
      rw [hβ]
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp (Tuple.sort α) α]
      exact hdeg
    have hP : ∏ i, gq (α i) = ∏ i, gq (β i) := (Equiv.prod_comp (Tuple.sort α) (fun i => gq (α i))).symm
    have hc : cls α = cls β := (cls_perm α (Tuple.sort α)).symm
    rw [hP, hc]
    rcases sorted_even β hm (fun k => he _) hbs with h | h | h | h | h
    · rw [h, show cls (rep 0 ∘ Fin.revPerm) = 0 by decide]
      simp only [Function.comp_apply]
      rw [Equiv.prod_comp Fin.revPerm (fun i => gq (rep 0 i))]
      simp [rep, gtab8, gq, Fin.prod_univ_eight] <;> norm_num
    · rw [h, show cls (rep 1 ∘ Fin.revPerm) = 1 by decide]
      simp only [Function.comp_apply]
      rw [Equiv.prod_comp Fin.revPerm (fun i => gq (rep 1 i))]
      simp [rep, gtab8, gq, Fin.prod_univ_eight] <;> norm_num
    · rw [h, show cls (rep 2 ∘ Fin.revPerm) = 2 by decide]
      simp only [Function.comp_apply]
      rw [Equiv.prod_comp Fin.revPerm (fun i => gq (rep 2 i))]
      simp [rep, gtab8, gq, Fin.prod_univ_eight] <;> norm_num
    · rw [h, show cls (rep 3 ∘ Fin.revPerm) = 3 by decide]
      simp only [Function.comp_apply]
      rw [Equiv.prod_comp Fin.revPerm (fun i => gq (rep 3 i))]
      simp [rep, gtab8, gq, Fin.prod_univ_eight] <;> norm_num
    · rw [h, show cls (rep 4 ∘ Fin.revPerm) = 4 by decide]
      simp only [Function.comp_apply]
      rw [Equiv.prod_comp Fin.revPerm (fun i => gq (rep 4 i))]
      simp [rep, gtab8, gq, Fin.prod_univ_eight] <;> norm_num
  · by_cases ho : ∀ k, α k % 2 = 1
    · have h1 : α = rep 5 := by
        have o0 := ho 0
        have o1 := ho 1
        have o2 := ho 2
        have o3 := ho 3
        have o4 := ho 4
        have o5 := ho 5
        have o6 := ho 6
        have o7 := ho 7
        simp only [Fin.sum_univ_eight] at hdeg
        funext k
        fin_cases k <;> simp [rep] <;> omega
      rw [h1, show cls (rep 5) = 5 by decide]
      simp [rep, gtab8, gq, Fin.prod_univ_eight]
    · simp only [not_forall] at he ho
      obtain ⟨i, hi⟩ := he
      obtain ⟨j, hj⟩ := ho
      have hi' : α i % 2 = 1 := by omega
      have hj' : α j % 2 = 0 := by omega
      have hc : cls α = 6 := by
        have h1 : cntP (fun v => v % 2 == 1) α ≠ 0 := by
          rw [Ne, cntP_eq_zero_iff]
          intro h
          have := h i
          simp [hi'] at this
        have h2 : cntP (fun v => v % 2 == 0) α ≠ 0 := by
          rw [Ne, cntP_eq_zero_iff]
          intro h
          have := h j
          simp [hj'] at this
        simp only [cls, h1, h2, if_false]
      rw [hc]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (gq_odd hi')

theorem rnd_eq (c : Fin 7) : rnd c = 32 / 105 * gtab8 c := by
  fin_cases c <;> simp [rnd, gtab8] <;> norm_num

/-! ## 4. With `τ(n) = 0` every shell is round in every degree `k ≤ 11` -/

/-- `κ_k`: the round part of every degree-`k` monomial sum is `κ_k · Π(αᵢ − 1)!! · |S_n| · n^{k/2}`. -/
def lam (k : ℕ) : ℚ := [1, 0, 1, 0, 4 / 5, 0, 8 / 15, 0, 32 / 105, 0, 16 / 105, 0].getD k 0

/-- A monomial of odd degree has exponents of both parities. -/
theorem mixed_of_odd (α : Fin 8 → ℕ) {k : ℕ} (hdeg : ∑ i, α i = k) (hk : k % 2 = 1) :
    ∃ i j, α i % 2 = 1 ∧ α j % 2 = 0 := by
  rcases parity_cases10 α with (he | ho) | h
  · exfalso
    have := he 0; have := he 1; have := he 2; have := he 3; have := he 4; have := he 5; have := he 6; have := he 7
    simp only [Fin.sum_univ_eight] at hdeg
    omega
  · exfalso
    have := ho 0; have := ho 1; have := ho 2; have := ho 3; have := ho 4; have := ho 5; have := ho 6; have := ho 7
    simp only [Fin.sum_univ_eight] at hdeg
    omega
  · exact h

/-- **With `τ(n) = 0`, every monomial sum of degree `k ≤ 11` on the shell `S_n` is the round sphere's.** -/
theorem msum_round_of_tau {n : ℕ} (hτ : tauQ n = 0) {k : ℕ} (hk : k ≤ 11) (α : Fin 8 → ℕ) (hdeg : ∑ i, α i = k) :
    (msum n α : ℚ) = lam k * (e8ShellDbl n).card * n ^ (k / 2) * ∏ i, gq (α i) := by
  have hodd : ∀ k' : ℕ, k' % 2 = 1 → ∑ i, α i = k' →
      (msum n α : ℚ) = lam k' * (e8ShellDbl n).card * n ^ (k' / 2) * ∏ i, gq (α i) := by
    intro k' hk' hd
    obtain ⟨i, j, hi, hj⟩ := mixed_of_odd α hd hk'
    rw [msum_mixed n hi hj, Finset.prod_eq_zero (Finset.mem_univ i) (gq_odd hi)]
    simp
  interval_cases k
  · have hα : α = 0 := funext fun i => (Finset.sum_eq_zero_iff.mp hdeg) i (Finset.mem_univ i)
    subst hα
    simp [msum, mono, lam, gq]
  · exact hodd 1 rfl hdeg
  · rw [msum_eq_classVal2 n α hdeg, classVal2_closed, ← prodg_eq2 α hdeg]
    simp only [κ2, lam]
    norm_num
    ring
  · exact hodd 3 rfl hdeg
  · rw [msum_eq_classVal4 n α hdeg, classVal4_closed, ← prodg_eq4 α hdeg]
    simp only [κ4, lam]
    norm_num
    ring
  · exact hodd 5 rfl hdeg
  · rw [msum_eq_classVal6 n α hdeg, classVal6_closed, ← prodg_eq6 α hdeg]
    simp only [κ6, lam]
    norm_num
    ring
  · exact hodd 7 rfl hdeg
  · rw [msum_closed n α hdeg, hτ, rnd_eq, ← prodg_eq8 α hdeg]
    simp only [lam]
    norm_num
    ring
  · exact hodd 9 rfl hdeg
  · rw [msum_eq_classVal10 n α hdeg, classVal10_closed, hτ, ← prodg_eq10 α hdeg]
    simp only [κ10, lam]
    norm_num
    ring
  · exact hodd 11 rfl hdeg

/-- **The power sums of the shell `S_n` of `E₈`, when `τ(n) = 0`.** -/
theorem e8Shell_powsum {n : ℕ} (hτ : tauQ n = 0) {k : ℕ} (hk : k ≤ 11) (u : Fin 8 → ℚ) :
    ∑ v ∈ e8Shell n, (v ⬝ᵥ u) ^ k = lam k / 2 ^ k * (e8ShellDbl n).card * n ^ (k / 2) * gq k * (u ⬝ᵥ u) ^ (k / 2) := by
  rw [e8Shell, Finset.sum_image fun a _ b _ h => halve_injective_vendored h]
  have hd : ∀ y : Fin 8 → ℤ, (halve y ⬝ᵥ u) ^ k = (∑ i, (y i : ℚ) * u i) ^ k / 2 ^ k := by
    intro y
    rw [← div_pow]
    congr 1
    simp only [dotProduct, halve, Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun y _ => hd y, ← Finset.sum_div, shell_dot_pow]
  have hw : ∀ f : Fin k → Fin 8, (∏ j, u (f j)) * (msum n (cnt f) : ℚ) =
      lam k * (e8ShellDbl n).card * n ^ (k / 2) * ((∏ j, u (f j)) * Bsum 8 (fun x => ∏ i, x i ^ cnt f i)) := by
    intro f
    rw [msum_round_of_tau hτ hk (cnt f) (cnt_deg f), Bsum_mono (cnt f) fun i => (cnt_le f i).trans hk]
    ring
  rw [Finset.sum_congr rfl fun f _ => hw f, ← Finset.mul_sum, ← Bsum_dot_pow, Bsum_pow 8 k hk u]
  have hu : ∑ i, u i ^ 2 = u ⬝ᵥ u := by simp only [dotProduct, sq]
  rw [hu]
  ring

/-- The sphere's moments in eight dimensions, in the shape the shells give them. -/
theorem sphereMoment_eq {k : ℕ} (hk : k ≤ 11) : sphereMoment 8 k = lam k * gq k / (2 ^ k * 2 ^ (k / 2)) := by
  interval_cases k <;> norm_num [sphereMoment, Finset.prod_range_succ, lam, gq]

/-! ## 5. Designs, and Lehmer's conjecture -/

/-- **If `τ(n) = 0`, the shell `S_n` of `E₈` is a spherical 11-design.** -/
theorem e8Shell_isDesign_eleven {n : ℕ} (hτ : tauQ n = 0) : IsDesign 11 (2 * n) (e8Shell n) := by
  intro k hk u
  rw [e8Shell_powsum hτ hk u, e8Shell_card, sphereMoment_eq hk, mul_pow]
  field_simp

/-- **If `τ(n) ≠ 0`, the shell `S_n` is not an 8-design**: its defect along `e₁` is `−(3/2) τ(n)`. -/
theorem e8Shell_not_isDesign_eight {n : ℕ} (hτ : tauQ n ≠ 0) : ¬ IsDesign 8 (2 * n) (e8Shell n) := by
  intro h
  have h0 := defect8_eq_zero_of_isDesign le_rfl h (Pi.single 0 1)
  have h1 := e8_defect_eq_tau_all n
  rw [h0, ← tauQ_eq] at h1
  apply hτ
  have h2 : ((-(3 / 2) * tauQ n : ℚ) : ℂ) = ((0 : ℚ) : ℂ) := by push_cast at h1 ⊢; exact h1.symm
  have h3 : -(3 / 2) * tauQ n = 0 := by exact_mod_cast h2
  linarith

/-- **`S_n` is a spherical 8-design exactly when `τ(n) = 0`.** -/
theorem e8Shell_isDesign_iff (n : ℕ) : IsDesign 8 (2 * n) (e8Shell n) ↔ tauQ n = 0 :=
  ⟨fun h => by_contra fun hτ => e8Shell_not_isDesign_eight hτ h,
    fun hτ k hk u => e8Shell_isDesign_eleven hτ k (by omega) u⟩

/-- **`S_n` is a spherical 11-design exactly when `τ(n) = 0`**: a shell that is an 8-design is an 11-design. -/
theorem e8Shell_isDesign_eleven_iff (n : ℕ) : IsDesign 11 (2 * n) (e8Shell n) ↔ tauQ n = 0 :=
  ⟨fun h => (e8Shell_isDesign_iff n).1 fun k hk u => h k (by omega) u, e8Shell_isDesign_eleven⟩

theorem tauQ_prime_eq_zero_iff {p : ℕ} (hp : p.Prime) : tauQ p = 0 ↔ RH.Rank16Holonomy.tau p = 0 := by
  have h : ((tauQ p : ℚ) : ℂ) = ((RH.Rank16Holonomy.tau p : ℤ) : ℂ) := (tauQ_hecke p).trans (RH.GLnGalois.tau_cast hp).symm
  constructor
  · intro h0
    rw [h0] at h
    exact_mod_cast h.symm
  · intro h0
    rw [h0] at h
    exact_mod_cast h

/-- **Lehmer's conjecture at the primes is that no prime shell of `E₈` is a spherical 8-design.** -/
theorem lehmerTau_iff_no_design :
    RH.PhaseIndependence.LehmerTau ↔ ∀ p : ℕ, p.Prime → ¬ IsDesign 8 (2 * p) (e8Shell p) := by
  simp only [RH.PhaseIndependence.LehmerTau, e8Shell_isDesign_iff]
  exact forall_congr' fun p => imp_congr_right fun hp => (not_congr (tauQ_prime_eq_zero_iff hp)).symm

/-- **Lehmer's conjecture at the primes is that no prime shell of `E₈` is a spherical 11-design.** -/
theorem lehmerTau_iff_no_design_eleven :
    RH.PhaseIndependence.LehmerTau ↔ ∀ p : ℕ, p.Prime → ¬ IsDesign 11 (2 * p) (e8Shell p) := by
  simp only [RH.PhaseIndependence.LehmerTau, e8Shell_isDesign_eleven_iff]
  exact forall_congr' fun p => imp_congr_right fun hp => (not_congr (tauQ_prime_eq_zero_iff hp)).symm

end RH.DimensionVelocity
