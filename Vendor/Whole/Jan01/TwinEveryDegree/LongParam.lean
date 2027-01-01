import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.LongStatements

/-!
# Prop. 2, the parametrisation (5): the `C ∈ M_j` with `Q ∣ BC + h` are `u + QW`, `W ∈ M_{j−k}`

Lichtman, p. 5: "Choose `u ≡ −h/B mod Q` of degree `< k`. All solutions of `BC + h = QZ` are given uniquely by `C = u + QW`,
`Z = v₀ + BW`, `v₀ = (h + Bu)/Q`, `W ∈ M_d`."

* **`sum_dvd_eq_sum_W`**: for `Q` monic of degree `k ≤ j`, `(B, Q) = 1`, `deg u < k`, `Q ∣ Bu + h`:
  `Σ_{C ∈ M_j, Q ∣ BC + h} f(C) = Σ_{W ∈ M_{j−k}} f(u + QW)`.
* **`divByMonic_eq`**: then `(B(u + QW) + h)/Q = (Bu + h)/Q + BW`.
* **`exists_u`**: such a `u` exists when `(B, Q) = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem monic_u_add {j k : ℕ} (hkj : k ≤ j) {Q u W : F[X]} (hQ : Q.Monic) (hQk : Q.natDegree = k)
    (hW : W.Monic) (hWd : W.natDegree = j - k) (hu : u.degree < k) :
    (u + Q * W).Monic ∧ (u + Q * W).natDegree = j := by
  have hQW : (Q * W).Monic := hQ.mul hW
  have hdeg : (Q * W).natDegree = j := by rw [hQ.natDegree_mul hW, hQk, hWd]; omega
  have hlt : u.degree < (Q * W).degree := by
    rw [degree_eq_natDegree hQW.ne_zero, hdeg]
    exact hu.trans_le (by exact_mod_cast hkj)
  exact ⟨hQW.add_of_right hlt, by rw [natDegree_add_eq_right_of_degree_lt hlt, hdeg]⟩

/-- **The parametrisation (5)**: `Σ_{C ∈ M_j, Q ∣ BC + h} f(C) = Σ_{W ∈ M_{j−k}} f(u + QW)`. -/
theorem sum_dvd_eq_sum_W {j k : ℕ} (hkj : k ≤ j) {B Q u h : F[X]} (hQ : Q.Monic) (hQk : Q.natDegree = k)
    (hBQ : IsCoprime B Q) (hu : u.degree < k) (hdiv : Q ∣ B * u + h) (f : F[X] → ℝ) :
    (∑ c : Fin j → F, haveI := Classical.propDecidable (Q ∣ B * monicOf j c + h);
        if Q ∣ B * monicOf j c + h then f (monicOf j c) else 0) =
      ∑ w : Fin (j - k) → F, f (u + Q * monicOf (j - k) w) := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun c => fun t : Fin (j - k) => ((monicOf j c - u) /ₘ Q).coeff t)
    (fun w => fun t : Fin j => (u + Q * monicOf (j - k) w).coeff t)
  · intro c _; exact mem_univ _
  · intro w _
    obtain ⟨hWm, hWd⟩ := monicOf_monic_natDegree (j - k) w
    obtain ⟨hm, hd⟩ := monic_u_add hkj hQ hQk hWm hWd hu
    rw [mem_filter, monicOf_of_coeff hm hd]
    refine ⟨mem_univ _, ?_⟩
    have : B * (u + Q * monicOf (j - k) w) + h = (B * u + h) + Q * (B * monicOf (j - k) w) := by ring
    rw [this]
    exact dvd_add hdiv (dvd_mul_right _ _)
  · -- left inverse
    intro c hc
    rw [mem_filter] at hc
    obtain ⟨hCm, hCd⟩ := monicOf_monic_natDegree j c
    -- `Q ∣ C − u`
    have hdvd : Q ∣ monicOf j c - u := by
      have h1 : Q ∣ B * (monicOf j c - u) := by
        have : B * (monicOf j c - u) = (B * monicOf j c + h) - (B * u + h) := by ring
        rw [this]; exact dvd_sub hc.2 hdiv
      exact hBQ.symm.dvd_of_dvd_mul_left h1
    have hlt : u.degree < (monicOf j c).degree := by
      rw [degree_eq_natDegree hCm.ne_zero, hCd]; exact hu.trans_le (by exact_mod_cast hkj)
    have hsub : (monicOf j c - u).Monic := hCm.sub_of_left hlt
    have hsubd : (monicOf j c - u).natDegree = j := by
      by_cases hu0 : u = 0
      · rw [hu0, sub_zero, hCd]
      · rw [natDegree_sub_eq_left_of_natDegree_lt, hCd]
        rw [hCd]; exact (natDegree_lt_iff_degree_lt hu0).2 (hu.trans_le (by exact_mod_cast hkj))
    have hfac : monicOf j c - u = Q * ((monicOf j c - u) /ₘ Q) := by
      have := modByMonic_add_div (monicOf j c - u) Q
      rw [(modByMonic_eq_zero_iff_dvd hQ).2 hdvd, zero_add] at this
      exact this.symm
    have hWm : ((monicOf j c - u) /ₘ Q).Monic := hQ.of_mul_monic_left (by rw [← hfac]; exact hsub)
    have hWd : ((monicOf j c - u) /ₘ Q).natDegree = j - k := by
      have := congrArg natDegree hfac
      rw [hQ.natDegree_mul hWm, hsubd, hQk] at this
      omega
    show (fun t : Fin j => (u + Q * monicOf (j - k)
      (fun t : Fin (j - k) => ((monicOf j c - u) /ₘ Q).coeff t)).coeff t) = c
    rw [monicOf_of_coeff hWm hWd, ← hfac, add_sub_cancel]
    funext t
    exact monicOf_coeff_fin c t
  · -- right inverse
    intro w _
    obtain ⟨hWm, hWd⟩ := monicOf_monic_natDegree (j - k) w
    obtain ⟨hm, hd⟩ := monic_u_add hkj hQ hQk hWm hWd hu
    show (fun t : Fin (j - k) => ((monicOf j (fun t : Fin j => (u + Q * monicOf (j - k) w).coeff t) - u) /ₘ Q).coeff t) = w
    rw [monicOf_of_coeff hm hd, add_sub_cancel_left, mul_divByMonic_cancel_left _ hQ]
    funext t
    exact monicOf_coeff_fin w t
  · -- the values
    intro c hc
    rw [mem_filter] at hc
    obtain ⟨hCm, hCd⟩ := monicOf_monic_natDegree j c
    have hdvd : Q ∣ monicOf j c - u := by
      have h1 : Q ∣ B * (monicOf j c - u) := by
        have : B * (monicOf j c - u) = (B * monicOf j c + h) - (B * u + h) := by ring
        rw [this]; exact dvd_sub hc.2 hdiv
      exact hBQ.symm.dvd_of_dvd_mul_left h1
    have hlt : u.degree < (monicOf j c).degree := by
      rw [degree_eq_natDegree hCm.ne_zero, hCd]; exact hu.trans_le (by exact_mod_cast hkj)
    have hsub : (monicOf j c - u).Monic := hCm.sub_of_left hlt
    have hfac : monicOf j c - u = Q * ((monicOf j c - u) /ₘ Q) := by
      have := modByMonic_add_div (monicOf j c - u) Q
      rw [(modByMonic_eq_zero_iff_dvd hQ).2 hdvd, zero_add] at this
      exact this.symm
    have hWm : ((monicOf j c - u) /ₘ Q).Monic := hQ.of_mul_monic_left (by rw [← hfac]; exact hsub)
    have hsubd : (monicOf j c - u).natDegree = j := by
      by_cases hu0 : u = 0
      · rw [hu0, sub_zero, hCd]
      · rw [natDegree_sub_eq_left_of_natDegree_lt, hCd]
        rw [hCd]; exact (natDegree_lt_iff_degree_lt hu0).2 (hu.trans_le (by exact_mod_cast hkj))
    have hWd : ((monicOf j c - u) /ₘ Q).natDegree = j - k := by
      have := congrArg natDegree hfac
      rw [hQ.natDegree_mul hWm, hsubd, hQk] at this
      omega
    show f (monicOf j c) = f (u + Q * monicOf (j - k) (fun t : Fin (j - k) => ((monicOf j c - u) /ₘ Q).coeff t))
    rw [monicOf_of_coeff hWm hWd, ← hfac, add_sub_cancel]

/-- **`(B(u + QW) + h)/Q = (Bu + h)/Q + BW`.** -/
theorem divByMonic_eq {B Q u h W : F[X]} (hQ : Q.Monic) (hdiv : Q ∣ B * u + h) :
    (B * (u + Q * W) + h) /ₘ Q = (B * u + h) /ₘ Q + B * W := by
  have hfac : B * u + h = Q * ((B * u + h) /ₘ Q) := by
    have := modByMonic_add_div (B * u + h) Q
    rw [(modByMonic_eq_zero_iff_dvd hQ).2 hdiv, zero_add] at this
    exact this.symm
  have : B * (u + Q * W) + h = Q * ((B * u + h) /ₘ Q + B * W) := by
    rw [mul_add Q, ← hfac]; ring
  rw [this, mul_divByMonic_cancel_left _ hQ]

/-- **A residue `u ≡ −h/B (mod Q)` of degree `< deg Q`** exists when `(B, Q) = 1`. -/
theorem exists_u {B Q h : F[X]} (hQ : Q.Monic) (hBQ : IsCoprime B Q) :
    ∃ u : F[X], u.degree < Q.natDegree ∧ Q ∣ B * u + h := by
  obtain ⟨s, t, hst⟩ := hBQ
  refine ⟨(-h * s) %ₘ Q, ?_, ?_⟩
  · rw [← degree_eq_natDegree hQ.ne_zero]; exact degree_modByMonic_lt _ hQ
  · have hmod : (-h * s) %ₘ Q = -h * s - Q * ((-h * s) /ₘ Q) := by
      have := modByMonic_add_div (-h * s) Q; linear_combination this
    rw [hmod]
    refine ⟨h * t - B * ((-h * s) /ₘ Q), ?_⟩
    linear_combination (-h) * hst

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.sum_dvd_eq_sum_W
#print axioms RH.TwinEveryDegree.divByMonic_eq
#print axioms RH.TwinEveryDegree.exists_u
