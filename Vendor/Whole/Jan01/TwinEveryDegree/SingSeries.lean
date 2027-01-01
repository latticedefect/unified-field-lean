import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.BBound

/-!
# The singular series `𝔖_q(h)` is a convergent product, the limit of its partial products over the primes of degree `≤ N`

For `h ≠ 0`: `singFactor h P − 1` is `1/(|P| − 1)` at `P ∣ h` (finitely many) and `−1/(|P| − 1)²` at `P ∤ h`, so its absolute values
are summable over the monic irreducible polynomials (**`summable_singFactor_sub_one`**), the product is multipliable
(**`multipliable_singFactor`**), and `𝔖_q(h) = lim_N Π_{deg P ≤ N} singFactor h P` (**`tendsto_prod_singFactor`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset Filter Topology

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem monicIrr_natDegree_pos (P : MonicIrr F) : 1 ≤ P.1.natDegree :=
  natDegree_pos_of_monic_irreducible P.2.1 P.2.2

theorem two_le_Qr {P : F[X]} (hd : 1 ≤ P.natDegree) : (2 : ℝ) ≤ Qr P := by
  have h2 := two_le_card (F := F)
  calc (2 : ℝ) ≤ Fintype.card F := h2
    _ = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ Qr P := pow_le_pow_right₀ (by linarith) hd

theorem inv_sq_sub_one_le {P : F[X]} (hd : 1 ≤ P.natDegree) :
    ((Qr P - 1) ^ 2)⁻¹ ≤ 4 * (sqrtQ F)⁻¹ ^ (3 * P.natDegree) := by
  have hQ2 := two_le_Qr (F := F) hd
  have hQ : Qr P = (sqrtQ F ^ P.natDegree) ^ 2 := Qr_eq P
  have hs := one_lt_sqrtQ (F := F)
  have hs0 := sqrtQ_pos (F := F)
  have hpos : 0 < Qr P - 1 := by linarith
  have hsq : Qr P ^ 2 / 4 ≤ (Qr P - 1) ^ 2 := by nlinarith
  have hQ3 : sqrtQ F ^ (3 * P.natDegree) ≤ Qr P ^ 2 := by
    rw [hQ, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hs.le (by nlinarith)
  rw [inv_pow, ← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
  calc sqrtQ F ^ (3 * P.natDegree) / 4 ≤ Qr P ^ 2 / 4 := by gcongr
    _ ≤ (Qr P - 1) ^ 2 := hsq

theorem abs_singFactor_sub_one_of_dvd {h P : F[X]} (hd : 1 ≤ P.natDegree) (hdvd : P ∣ h) :
    |singFactor h P - 1| ≤ 1 := by
  classical
  have hQ2 := two_le_Qr (F := F) hd
  have hQ0 : Qr P ≠ 0 := by linarith
  have hQ1 : Qr P - 1 ≠ 0 := by linarith
  have hval : singFactor h P - 1 = 1 / (Qr P - 1) := by
    unfold singFactor
    rw [if_pos hdvd]
    have e : polyNorm P = Qr P := rfl
    have h1 : 1 - (Qr P)⁻¹ = (Qr P - 1) / Qr P := by field_simp
    rw [e, h1, inv_div, div_sub_one hQ1]
    congr 1; ring
  rw [hval, abs_of_pos (div_pos one_pos (by linarith)), div_le_one (by linarith)]
  linarith

theorem abs_singFactor_sub_one_of_not_dvd {h P : F[X]} (hd : 1 ≤ P.natDegree) (hdvd : ¬ P ∣ h) :
    |singFactor h P - 1| ≤ 4 * (sqrtQ F)⁻¹ ^ (3 * P.natDegree) := by
  classical
  have hQ2 := two_le_Qr (F := F) hd
  have hp1 : 0 < Qr P - 1 := by linarith
  have hval : singFactor h P - 1 = -((Qr P - 1) ^ 2)⁻¹ := by
    unfold singFactor
    rw [if_neg hdvd]
    have e : polyNorm P = Qr P := rfl
    rw [e]; ring
  rw [hval, abs_neg, abs_of_pos (inv_pos.2 (pow_pos hp1 2))]
  exact inv_sq_sub_one_le hd

theorem mem_primeDivisors_of_dvd {h P : F[X]} (hh : h ≠ 0) (hm : P.Monic) (hi : Irreducible P) (hdvd : P ∣ h) :
    P ∈ primeDivisors h := by
  obtain ⟨Q, hQ, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hh hi hdvd
  have hQm : Q.Monic := by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor Q hQ]
    exact Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ).ne_zero
  rw [Polynomial.eq_of_monic_of_associated hm hQm hassoc, mem_primeDivisors]
  exact hQ

/-- **The factors of `𝔖_q(h)` minus one are absolutely summable.** -/
theorem summable_singFactor_sub_one {h : F[X]} (hh : h ≠ 0) :
    Summable fun P : MonicIrr F => |singFactor h P.1 - 1| := by
  classical
  refine summable_of_sum_le (fun P => abs_nonneg _) (c := (primeDivisors h).card + 4 * (thetaQ F)⁻¹) fun s => ?_
  obtain ⟨N, hN⟩ : ∃ N, ∀ P ∈ s, P.1.natDegree ≤ N :=
    ⟨s.sup fun P => P.1.natDegree, fun P hP => Finset.le_sup (f := fun P : MonicIrr F => P.1.natDegree) hP⟩
  have hinj : Set.InjOn (fun P : MonicIrr F => P.1) ↑s := fun a _ b _ hab => Subtype.ext hab
  rw [← sum_filter_add_sum_filter_not s (fun P : MonicIrr F => P.1 ∣ h)]
  gcongr
  · calc ∑ P ∈ s.filter (fun P : MonicIrr F => P.1 ∣ h), |singFactor h P.1 - 1|
        ≤ ∑ P ∈ s.filter (fun P : MonicIrr F => P.1 ∣ h), (1 : ℝ) :=
          sum_le_sum fun P hP => abs_singFactor_sub_one_of_dvd (monicIrr_natDegree_pos P) (mem_filter.1 hP).2
      _ = ((s.filter fun P : MonicIrr F => P.1 ∣ h).card : ℝ) := by rw [sum_const, nsmul_one]
      _ ≤ (primeDivisors h).card := by
          exact_mod_cast card_le_card_of_injOn (fun P : MonicIrr F => P.1)
            (fun P hP => mem_primeDivisors_of_dvd hh P.2.1 P.2.2 (mem_filter.1 hP).2)
            (fun a _ b _ hab => Subtype.ext hab)
  · calc ∑ P ∈ s.filter (fun P : MonicIrr F => ¬ P.1 ∣ h), |singFactor h P.1 - 1|
        ≤ ∑ P ∈ s, 4 * (sqrtQ F)⁻¹ ^ (3 * P.1.natDegree) :=
          (sum_le_sum fun P hP =>
            abs_singFactor_sub_one_of_not_dvd (monicIrr_natDegree_pos P) (mem_filter.1 hP).2).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P _ _ => by positivity)
      _ = ∑ Q ∈ s.image (fun P : MonicIrr F => P.1), 4 * (sqrtQ F)⁻¹ ^ (3 * Q.natDegree) := by
          rw [sum_image hinj]
      _ ≤ ∑ Q ∈ primesUpTo F N, 4 * (sqrtQ F)⁻¹ ^ (3 * Q.natDegree) := by
          refine sum_le_sum_of_subset_of_nonneg (fun Q hQ => ?_) (fun Q _ _ => by positivity)
          obtain ⟨P, hP, rfl⟩ := mem_image.1 hQ
          exact mem_primesUpTo.2 ⟨P.2.1, P.2.2, hN P hP⟩
      _ = 4 * ∑ Q ∈ primesUpTo F N, (sqrtQ F)⁻¹ ^ (3 * Q.natDegree) := by rw [mul_sum]
      _ ≤ 4 * (thetaQ F)⁻¹ := by gcongr; exact sum_primes_le N

/-- **`𝔖_q(h)` is a convergent product.** -/
theorem multipliable_singFactor {h : F[X]} (hh : h ≠ 0) : Multipliable fun P : MonicIrr F => singFactor h P.1 := by
  have hs : Summable fun P : MonicIrr F => singFactor h P.1 - 1 :=
    (summable_abs_iff.1 (summable_singFactor_sub_one hh))
  have := Real.multipliable_one_add_of_summable hs
  simpa using this

open Classical in
/-- The primes of degree `≤ N`, as a finite set of `MonicIrr F`. -/
def primesUpToSub (N : ℕ) : Finset (MonicIrr F) :=
  ((primesUpTo F N).subtype fun P : F[X] => P.Monic ∧ Irreducible P : Finset {P : F[X] // P.Monic ∧ Irreducible P})

theorem prod_primesUpToSub (N : ℕ) (f : F[X] → ℝ) :
    ∏ P ∈ primesUpToSub (F := F) N, f P.1 = ∏ P ∈ primesUpTo F N, f P := by
  classical
  have := Finset.prod_subtype_eq_prod_filter (s := primesUpTo F N) (p := fun P : F[X] => P.Monic ∧ Irreducible P) f
  rw [Finset.filter_true_of_mem (fun P hP => ⟨(mem_primesUpTo.1 hP).1, (mem_primesUpTo.1 hP).2.1⟩)] at this
  exact this

theorem mem_primesUpToSub {N : ℕ} {P : MonicIrr F} : P ∈ primesUpToSub N ↔ P.1.natDegree ≤ N := by
  classical
  unfold primesUpToSub
  exact Finset.mem_subtype.trans (mem_primesUpTo.trans ⟨fun h => h.2.2, fun h => ⟨P.2.1, P.2.2, h⟩⟩)

/-- **`𝔖_q(h)` is the limit of its partial products over the primes of degree `≤ N`.** -/
theorem tendsto_prod_singFactor {h : F[X]} (hh : h ≠ 0) :
    Tendsto (fun N => ∏ P ∈ primesUpTo F N, singFactor h P) atTop (𝓝 (singSeries F h)) := by
  have hmul := (multipliable_singFactor hh).hasProd
  have hg : Tendsto (fun N => primesUpToSub (F := F) N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup fun P => P.1.natDegree, fun N hN P hP => ?_⟩
    exact mem_primesUpToSub.2 (le_trans (Finset.le_sup (f := fun P : MonicIrr F => P.1.natDegree) hP) hN)
  have := hmul.comp hg
  refine this.congr fun N => ?_
  simp only [Function.comp]
  exact prod_primesUpToSub N (singFactor h)

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.multipliable_singFactor
#print axioms RH.TwinEveryDegree.tendsto_prod_singFactor
