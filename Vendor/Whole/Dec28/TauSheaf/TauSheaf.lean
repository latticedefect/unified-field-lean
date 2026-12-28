import Vendor.Whole.Dec18.TurokCmHartnollMp.TowerCancellation

/-!
# Ramanujan for `τ` from Weil II: the `Sym¹⁰` sheaf and the tower identity

Tom, 2026-12-28: "Yes, τ via sheaf", "Write τ's Ramanujan from weightBound, naming the Sym¹⁰ sheaf and tower identity".

The tree's reduction (`RH.TowerCancellation`, December 18): over `𝔽_q`, `q = pⁿ`, the Lefschetz sum
`towerSum p n = Σ_{4A³+27B² ≠ 0} h₁₀(a_E, q)` (the `Sym¹⁰` trace of Frobenius of `E : y² = x³ + Ax + B`, summed over the
`(A, B)` plane) satisfies, given the tower identity `TowerLefschetz p` (`towerSum p n = (pⁿ − 1)(−1 − (αⁿ + βⁿ))`,
`α + β = τ(p)`, `αβ = p¹¹`), `|τ(p)| ≤ 2p^{11/2}` exactly when the normalised sums `towerSum p n/(pⁿ − 1) + 1` are
`O(p^{11n/2})` (`ramanujan_iff_cancellation`). That cancellation is what Weil II gives.

**The sheaf.** Over the smooth affine surface `X = {(A, B) : 4A³ + 27B² ≠ 0}` over `𝔽_p` the family `y² = x³ + Ax + B` is a
genuine family of elliptic curves (no stack), and `ℱ = Sym¹⁰ R¹π_*ℚ_ℓ` is a lisse sheaf whose trace of Frobenius at an
`𝔽_q`-point `(A, B)` is `h₁₀(a_E, q)`; by Hasse's bound (in the tree, `RH.FreyStitch.hasse_bound`) it is pure of weight 10.
`X → (j-line)` is a `𝔾_m`-family by `(A, B) ↦ (u⁴A, u⁶B)`, so `H^*_c(X, ℱ)` is `H¹_c(j-line, ℱ)` tensored with
`H^*_c(𝔾_m)`, and the Grothendieck–Lefschetz trace formula reads `towerSum p n = −(pⁿ − 1) Σ_{z ∈ H} zⁿ` with `H` the
Frobenius eigenvalues on `H¹_c(j-line ⊗ 𝔽̄_p, ℱ)` (`H⁰_c = H²_c = 0` for the irreducible `Sym¹⁰`). Weil II with
coefficients, AxiomMath/Stacks' `Stacks.EtaleCohomology.LAdicSheaf.weightBound` (Tag 03VH, in `Ports/AxiomWeil`,
compiling), applied to the weight-0 twist `ℱ(5)` (whose Frobenius eigenvalues have size 1: `HasDeligneConclusions`), puts
every `z ∈ H` at weight `w ≤ 1 + 10`: `‖z‖ ≤ p^{11/2}`. That is the input `Sym10Sheaf p` here, stated as what it gives:
a multiset `H` of complex numbers of size at most `p^{11/2}` with the trace formula for every `n`. It speaks only of
elliptic curves over finite fields; `τ` does not appear in it.

**The tower identity** `TowerLefschetz p` is where `τ` enters: `H` is the photon `1` and `τ`'s pair `α, β` (Eichler–Selberg,
Ihara, Deligne), checked in the tree at `n = 1` for `p ≤ 19` (`RH.LefschetzTau.lefschetz_tau`) and at `n = 2` for `p = 5, 7`
(`tower_two`).

* `Sym10Sheaf`, `Sym10SheafW` (the same with each `z` a Weil number of weight `w ≤ 11`, the shape of `weightBound`'s
  `IsCharpolyMixedOfWeightLE`), `sym10Sheaf_of_weights`;
* `cancellation_of_sheaf`: the sheaf input gives the cancellation, `C = #H + 1`;
* `ramanujan_of_sheaf`: with the tower identity, `|τ(p)| ≤ 2p^{11/2}`;
* `deligneBound_of_sheaf`: the two inputs at every `p ≥ 5` give `DeligneBound` (`p = 2, 3` are checked directly).
-/

set_option autoImplicit false

noncomputable section

open RH.Rank16Holonomy RH.TowerCancellation

namespace RH.TauSheaf

/-- **The `Sym¹⁰` sheaf input at `p`** (Grothendieck–Lefschetz and Weil II for `Sym¹⁰ R¹π_*ℚ_ℓ` on the `(A, B)` surface): a
multiset `H` (the Frobenius eigenvalues on `H¹_c` of the `j`-line with `Sym¹⁰` coefficients) of size at most `p^{11/2}` with
`towerSum p n = −(pⁿ − 1) Σ_{z ∈ H} zⁿ` for every `n ≥ 1`. -/
def Sym10Sheaf (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ H : Multiset ℂ, (∀ z ∈ H, ‖z‖ ≤ (p : ℝ) ^ ((11 : ℝ) / 2)) ∧
    ∀ n, 1 ≤ n → (towerSum p n : ℂ) = -((p : ℂ) ^ n - 1) * (H.map (· ^ n)).sum

/-- **The same in `weightBound`'s form**: every eigenvalue a complex number of size `p^{w/2}` with an integer weight
`w ≤ 11` (`IsCharpolyMixedOfWeightLE` for the untwisted sheaf in degree 1). -/
def Sym10SheafW (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ H : Multiset ℂ, (∀ z ∈ H, ∃ w : ℤ, w ≤ 11 ∧ ‖z‖ = (p : ℝ) ^ ((w : ℝ) / 2)) ∧
    ∀ n, 1 ≤ n → (towerSum p n : ℂ) = -((p : ℂ) ^ n - 1) * (H.map (· ^ n)).sum

/-- Weights at most 11 give sizes at most `p^{11/2}`. -/
theorem sym10Sheaf_of_weights (p : ℕ) [hp : Fact p.Prime] (h : Sym10SheafW p) : Sym10Sheaf p := by
  obtain ⟨H, hw, htr⟩ := h
  refine ⟨H, fun z hz => ?_, htr⟩
  obtain ⟨w, hw11, hz⟩ := hw z hz
  rw [hz]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by
    have : (w : ℝ) ≤ 11 := by exact_mod_cast hw11
    linarith)

/-- **The sheaf input gives the cancellation**: `|towerSum p n/(pⁿ − 1) + 1| = |1 − Σ_{z ∈ H} zⁿ| ≤ (#H + 1) p^{11n/2}`. -/
theorem cancellation_of_sheaf (p : ℕ) [hp : Fact p.Prime] (h : Sym10Sheaf p) : Cancellation p := by
  obtain ⟨H, hH, htr⟩ := h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hR : Real.sqrt ((p : ℝ) ^ 11) = (p : ℝ) ^ ((11 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨(Multiset.card H : ℝ) + 1, fun n hn => ?_⟩
  set R := (p : ℝ) ^ ((11 : ℝ) / 2) with hRdef
  have hR1 : 1 ≤ R := Real.one_le_rpow hp1.le (by norm_num)
  have hq : (1 : ℝ) < (p : ℝ) ^ n := one_lt_pow₀ hp1 (by omega)
  have hq' : (p : ℝ) ^ n - 1 ≠ 0 := by linarith
  have hqC : (p : ℂ) ^ n - 1 ≠ 0 := by
    have : ((p : ℝ) ^ n - 1 : ℝ) = ((p : ℂ) ^ n - 1 : ℂ) := by push_cast; ring
    rw [← this]; exact_mod_cast hq'
  -- the normalised sum is `1 − Σ zⁿ`
  have hkey : (((towerSum p n : ℝ) / ((p : ℝ) ^ n - 1) + 1 : ℝ) : ℂ) = 1 - (H.map (· ^ n)).sum := by
    push_cast
    rw [htr n hn]
    field_simp
    ring
  have hsum : ‖(H.map (· ^ n)).sum‖ ≤ (Multiset.card H : ℝ) * R ^ n := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    calc (H.map (fun z => ‖z ^ n‖)).sum ≤ (H.map (fun _ => R ^ n)).sum := by
          refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hH z hz) n
      _ = (Multiset.card H : ℝ) * R ^ n := by simp
  have hRn : 1 ≤ R ^ n := one_le_pow₀ hR1
  rw [hR, ← Real.norm_eq_abs, ← Complex.norm_real, hkey]
  calc ‖1 - (H.map (· ^ n)).sum‖ ≤ ‖(1 : ℂ)‖ + ‖(H.map (· ^ n)).sum‖ := norm_sub_le _ _
    _ ≤ 1 + (Multiset.card H : ℝ) * R ^ n := by rw [norm_one]; linarith
    _ ≤ ((Multiset.card H : ℝ) + 1) * R ^ n := by nlinarith

/-- **Ramanujan for `τ` at `p` from the `Sym¹⁰` sheaf and the tower identity**: `|τ(p)| ≤ 2p^{11/2}`. -/
theorem ramanujan_of_sheaf (p : ℕ) [Fact p.Prime] (hS : Sym10Sheaf p) (hT : TowerLefschetz p) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
  (ramanujan_iff_cancellation p hT).2 (cancellation_of_sheaf p hS)

/-- **Deligne's bound for `τ` from the `Sym¹⁰` sheaf and the tower identity at every prime `p ≥ 5`**: `DeligneBound`
(`|τ(p)| ≤ 2p^{11/2}` at every prime; `p = 2, 3` are checked in the tree). -/
theorem deligneBound_of_sheaf
    (h : ∀ p, ∀ hp : p.Prime, 5 ≤ p → @Sym10Sheaf p ⟨hp⟩ ∧ @TowerLefschetz p ⟨hp⟩) : DeligneBound :=
  (deligneBound_iff_cancellation fun p hp h5 => (h p hp h5).2).2
    fun p hp h5 => @cancellation_of_sheaf p ⟨hp⟩ (h p hp h5).1

end RH.TauSheaf
