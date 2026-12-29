import Vendor.Whole.Dec29.WeilES.DeuringSelberg

/-!
# The weighted curve sums are class-number sums: Eichler–Selberg in weights 4 and 6, and `τ`'s floor as weight 12

Tom, 2026-12-29: "wire that up its huge". One weighted tiling of the `PSL₂(ℤ)` tree carries the Kronecker–Hurwitz relation
(`RH.DeuringCount.khPrime`), the amplituhedron's defect (`RH.DefectJoin.chain_hurwitz`), and, with the weight `h_k(t, p)` in
place of `1`, the traces of the Hecke operators. Deuring's count by trace (`DeuringCount p`, proved at every prime `p ≥ 5` in
`RH.DeuringCount.deuringCount_proved`) is what turns a sum over curves into a sum over class numbers, for every weight at once.

* `lefschetzSum_eq_classSum`: given `DeuringCount p`, for every `k`, the `Sym^k` Lefschetz sum over the elliptic curves
  `y² = x³ + Ax + B` over `𝔽_p` is `(p − 1)/2 · Σ_{t² < 4p} h_k(t, p) H(4p − t²)`.
* `classRelation_two`, `classRelation_four`: with the tree's fibre-product counts in weights 4 and 6 (`lefschetzSum_two`,
  `lefschetzSum_four`: `−(p − 1)` at every prime, no cusp forms), `Σ_t h₂(t, p) H(4p − t²) = −2` and
  `Σ_t h₄(t, p) H(4p − t²) = −2`: the Eichler–Selberg trace formula for `T_p` on `S₄ = S₆ = 0` at every prime `p ≥ 5`.
* `classRelation_odd`: for odd `k` the weighted class sum vanishes.
* `towerOne_iff_eichlerSelberg`: given `DeuringCount p`, `τ`'s first floor `TowerOne p` is the Eichler–Selberg formula in
  weight 12: the same identity, with `S₁₂ = ℂΔ` contributing `τ(p)`.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.TowerCancellation RH.LefschetzTau RH.Rank16Holonomy

namespace RH.WeilES

/-- The weighted class-number sum `Σ_{t² < 4p} h_k(t, p) H(4p − t²)`. -/
def weightedClassSum (p k : ℕ) : ℚ :=
  ((hasseRange p).map fun t => (symTrace k t p : ℚ) * hurwitzH (4 * p - t ^ 2).toNat).sum

/-- **A weighted curve sum is a class-number sum** (given Deuring's count): for every `k`, the `Sym^k` Lefschetz sum over the
nonsingular short Weierstrass models over `𝔽_p` is `(p − 1)/2 · Σ_{t² < 4p} h_k(t, p) H(4p − t²)`. -/
theorem lefschetzSum_eq_classSum (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (hD : DeuringCount p) (k : ℕ) :
    (lefschetzSum k p : ℚ) = ((p : ℚ) - 1) / 2 * weightedClassSum p k := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  set N : Finset (ZMod p × ZMod p) := univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 with hN
  set tr : ZMod p × ZMod p → ℤ := fun ab => (shortW ab.1 ab.2).traceOfFrobenius with htr
  have hsum : lefschetzSum k p = ∑ ab ∈ N, symTrace k (tr ab) p := by
    rw [lefschetzSum_eq_zmod p hp2 k, ← Fintype.sum_prod_type', hN, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases h : 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0
    · rw [if_pos h, if_neg (not_not.2 h)]
    · rw [if_neg h, if_pos h]
      simp only [htr]
      rw [RH.WeilFamily.traceOfFrobenius_shortW hF _ _ h, charSum]
  have hmaps : ∀ ab ∈ N, tr ab ∈ (hasseRange p).toFinset := fun ab hab =>
    List.mem_toFinset.2 (trace_mem_hasseRange p h2 ab.1 ab.2 (Finset.mem_filter.1 hab).2)
  have hfib : ∑ ab ∈ N, symTrace k (tr ab) p =
      ∑ t ∈ (hasseRange p).toFinset, ((modelsWithTrace p t).card : ℤ) * symTrace k t p := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun t => symTrace k t p)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hN, Finset.filter_filter]
    rfl
  rw [hsum, hfib, List.sum_toFinset _ (nodup_hasseRange p), Int.cast_list_sum, List.map_map, weightedClassSum,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply]
  push_cast
  rw [hD t ht]
  ring

private theorem pred_ne_zero' (p : ℕ) [hp : Fact p.Prime] : ((p : ℚ) - 1) ≠ 0 := by
  have : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  linarith

/-- **Eichler–Selberg in weight 4 at every prime `p ≥ 5`** (given Deuring's count): `Σ_{t² < 4p} (t² − p) H(4p − t²) = −2`,
the trace formula for `T_p` on `S₄ = 0`. -/
theorem classRelation_two (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (hD : DeuringCount p) : weightedClassSum p 2 = -2 := by
  have h := lefschetzSum_eq_classSum p h5 hD 2
  rw [lefschetzSum_two p h5] at h
  have hne := pred_ne_zero' p
  push_cast at h
  field_simp at h
  linarith

/-- **Eichler–Selberg in weight 6 at every prime `p ≥ 5`** (given Deuring's count): `Σ_{t² < 4p} h₄(t, p) H(4p − t²) = −2`,
the trace formula for `T_p` on `S₆ = 0`. -/
theorem classRelation_four (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (hD : DeuringCount p) : weightedClassSum p 4 = -2 := by
  have h := lefschetzSum_eq_classSum p h5 hD 4
  rw [lefschetzSum_four p h5] at h
  have hne := pred_ne_zero' p
  push_cast at h
  field_simp at h
  linarith

/-- For odd `k` the weighted class sum vanishes (given Deuring's count). -/
theorem classRelation_odd (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (hD : DeuringCount p) {k : ℕ} (hk : Odd k) :
    weightedClassSum p k = 0 := by
  have h := lefschetzSum_eq_classSum p h5 hD k
  rw [lefschetzSum_odd p h5 hk] at h
  have hne := pred_ne_zero' p
  push_cast at h
  have : ((p : ℚ) - 1) / 2 ≠ 0 := div_ne_zero hne two_ne_zero
  exact (mul_eq_zero.1 h.symm).resolve_left this

/-- **`τ`'s first floor is Eichler–Selberg in weight 12** (given Deuring's count): `TowerOne p ↔ EichlerSelberg12 p`. -/
theorem towerOne_iff_eichlerSelberg (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (hD : DeuringCount p) :
    TowerOne p ↔ EichlerSelberg12 p := by
  have h := lefschetzSum_eq_classSum p h5 hD 10
  rw [← towerSum_one_eq_lefschetzSum p h5] at h
  have hne := pred_ne_zero' p
  unfold TowerOne EichlerSelberg12
  rw [divisor_term_prime hp.out]
  change _ ↔ (tau p : ℚ) = -(1 / 2) * weightedClassSum p 10 - 1 / 2 * 2
  constructor
  · intro hT
    have hq : (towerSum p 1 : ℚ) = ((p : ℚ) - 1) * (-1 - tau p) := by exact_mod_cast hT
    rw [hq] at h
    field_simp at h
    linarith
  · intro hE
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [h, hE]
    ring

end RH.WeilES
