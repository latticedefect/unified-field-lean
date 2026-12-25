import Vendor.Whole.Dec25.EichlerNew.AtkinLehner
import Vendor.FLT.Theorems.Thm_ModularForm_sturm_bound_Gamma0
import Vendor.FLT.Theorems.Thm_ModularCurve_Gamma0_index
import Vendor.FLT.Theorems.Thm_ModularCurve_dedekindPsi_prime
import Vendor.FLT.Theorems.Thm_CuspForm_finiteDimensional_Gamma0

/-!
# The open half of Eichler's link, N3: distinct eigenvalue systems give independent forms; the Sturm bound at level 2

**What is new here**, for every `n ≥ 1`, `k = n + 2`:
* `coeffLin k`: the `q`-expansion coefficients `CuspForm (Γ₀(2)) k →ₗ (ℕ → ℂ)`, **injective** (`coeffLin_injective`:
  a cusp form is the sum of its `q`-series).
* `linearIndependent_of_joint`: nonzero joint eigenvectors of a family of linear maps with pairwise different eigenvalue
  systems are linearly independent (induction, killing one vector by `f_p − μ_j(p)`).
* `seqOp n p`: the Hecke operator of level 2 on coefficient sequences, `c ↦ (m ↦ c(pm) + [p odd, p ∣ m] p^{n+1} c(m/p))`;
  `seqOp_eigen`: the sequence `m ↦ λ_a(m)` of every joint eigenvector is an eigen-sequence, eigenvalue `λ_a(p)`.
  `eigenval_eq_of_primes`: two unit-invariant eigenvectors with the same `λ(p)` at every prime have the same `λ(m)` for
  every `m` (strong induction through the Hecke relations).
* `systems n`: the set of distinct eigenvalue systems `m ↦ λ_a(m)` among the `invDim n` unit-invariant joint
  eigenvectors, `numSystems n` its size, `numSystems_le_invDim`.
* **`numSystems_le_finrank`**: `numSystems n ≤ dim S_{n+2}(Γ₀(2))`: the forms of distinct systems are independent.
* **The Sturm bound at level 2**: `index_Gamma0_two` (`[SL₂(ℤ) : Γ₀(2)] = 3`), `cuspForm_eq_zero_of_coeff` (a cusp form
  of weight `k` on `Γ₀(2)` whose coefficients `1, …, ⌊3k/12⌋` vanish is `0`), `cuspForm_eq_of_coeff`,
  **`finrank_le_sturm`**: `dim S_k(Γ₀(2)) ≤ ⌊3k/12⌋`; at `k = n + 2`, `finrank_le_quarter`: `≤ ⌊(n+2)/4⌋`.
  (The true dimension is `⌊k/4⌋ − 1`; this upper bound is off by one, because the Fermat tree's Sturm bound counts
  zeros at `∞` only.)
* **`numSystems_le_finrank_le`**: `numSystems n ≤ dim S_{n+2}(Γ₀(2)) ≤ ⌊(n+2)/4⌋`.

**Used by name.** The Fermat tree: `ModularForm.sturm_bound_Gamma0` (`Vendor/FLT/Theorems/
Thm_ModularForm_sturm_bound_Gamma0.lean`), `ModularCurve.Gamma0_index` (`Thm_ModularCurve_Gamma0_index.lean`,
`[SL₂(ℤ) : Γ₀(N)] = ψ(N)`), `ModularCurve.dedekindPsi_prime`, `CuspForm.finiteDimensional_Gamma0`. Part B:
`RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two`. Part C: `eigenval`, `evec`, `TU_mulVec_evec`, `eigenval_eq_of`,
`eigenval_mul_prime_odd`, `card_invariant`, `exists_form`. Part A: `TU_mul`, `T_mul_two`. Mathlib:
`ModularForm.qExpansion_add`, `ModularForm.qExpansion_smul`, `ModularForm.hasSum_qExpansion`,
`CuspFormClass.qExpansion_coeff_zero`, `CuspForm.toModularFormₗ_injective`, `LinearIndependent.of_comp`,
`LinearIndependent.fintype_card_le_finrank`. (The OpenAI port's `Tone.sturm`,
`Ports/OpenaiErh/OAI/NumberTheory/RankCircuits/XL/Classic/Sturm.lean`, is weight 2 on `Γ₁(N)` with an unnamed bound;
the Fermat tree's is the one with the explicit `⌊k·index/12⌋`.)

The instances: the imports bring grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerNew

open RH.EichlerHurwitz RH.EichlerLink Matrix Finset CongruenceSubgroup UpperHalfPlane ModularFormClass
open scoped MatrixGroups

/-! ## 1. The coefficient map is injective -/

/-- The `q`-expansion coefficients of a cusp form of weight `k` on `Γ₀(2)`, as a linear map. -/
def coeffLin (k : ℤ) : CuspForm (Gamma0 2) k →ₗ[ℂ] (ℕ → ℂ) where
  toFun f m := (qExpansion 1 f).coeff m
  map_add' f g := by
    funext m
    simp only [Pi.add_apply]
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two f g,
      map_add]
  map_smul' c f := by
    funext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two c f,
      PowerSeries.coeff_smul, smul_eq_mul]

theorem coeffLin_apply (k : ℤ) (f : CuspForm (Gamma0 2) k) (m : ℕ) : coeffLin k f m = (qExpansion 1 f).coeff m := rfl

/-- **A cusp form on `Γ₀(2)` is determined by its `q`-expansion.** -/
theorem coeffLin_injective (k : ℤ) : Function.Injective (coeffLin k) := by
  intro f g h
  have hfg : ∀ m, (qExpansion 1 f).coeff m = (qExpansion 1 g).coeff m := fun m => congrFun h m
  have hΓ := RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two
  have : Fact (IsCusp OnePoint.infty (((Gamma0 2 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  ext τ
  have h1 := ModularForm.hasSum_qExpansion one_pos (f := f) hΓ τ
  have h2 := ModularForm.hasSum_qExpansion one_pos (f := g) hΓ τ
  simp only [hfg] at h1
  exact h1.unique h2

theorem eq_of_coeff {k : ℤ} {f g : CuspForm (Gamma0 2) k} (h : ∀ m, (qExpansion 1 f).coeff m = (qExpansion 1 g).coeff m) :
    f = g :=
  coeffLin_injective k (funext h)

/-! ## 2. Joint eigenvectors with different eigenvalue systems are independent -/

/-- **Nonzero joint eigenvectors with pairwise different eigenvalue systems are linearly independent.** -/
theorem linearIndependent_of_joint {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : κ → V →ₗ[K] V) (v : ι → V) (μ : ι → κ → K) (hv : ∀ i, v i ≠ 0)
    (he : ∀ i p, f p (v i) = μ i p • v i) (hinj : Function.Injective μ) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro g _ i hi; simp at hi
  | insert j s hj ih =>
    intro g hg
    have hs : ∀ i ∈ s, g i = 0 := by
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      obtain ⟨p, hp⟩ : ∃ p, μ i p ≠ μ j p := by
        by_contra hc
        push_neg at hc
        exact hij (hinj (funext hc))
      have e1 : ∑ i ∈ insert j s, (g i * (μ i p - μ j p)) • v i =
          f p (∑ i ∈ insert j s, g i • v i) - μ j p • ∑ i ∈ insert j s, g i • v i := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, he, smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      rw [hg, map_zero, smul_zero, sub_zero, Finset.sum_insert hj, sub_self, mul_zero, zero_smul, zero_add] at e1
      have := ih (fun i => g i * (μ i p - μ j p)) e1 i hi
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hp)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun i hi => by rw [hs i hi, zero_smul]), add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right (hv _)
    · exact hs i hi

/-! ## 3. The Hecke operators on coefficient sequences -/

/-- The Hecke operator of level 2 at `p` on sequences: `c ↦ (m ↦ c(pm) + [p ≠ 2, p ∣ m] p^{n+1} c(m/p))`. -/
def seqOp (n p : ℕ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun c m := c (p * m) + if p ≠ 2 ∧ p ∣ m then (p : ℂ) ^ (n + 1) * c (m / p) else 0
  map_add' c d := by
    funext m
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r c := by
    funext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem TU_mul_two (n m : ℕ) : TU n m * TU n 2 = TU n (2 * m) := by
  rw [TU_mul, T_mul_two]; rfl

/-- **`λ(2m) = λ(m) λ(2)`**, for every `m`. -/
theorem eigenval_two_mul (n : ℕ) (a : Idx n) (m : ℕ) : eigenval n a (2 * m) = eigenval n a m * eigenval n a 2 := by
  apply eigenval_eq_of
  rw [← TU_mul_two, ← Matrix.mulVec_mulVec, TU_mulVec_evec, Matrix.mulVec_smul, TU_mulVec_evec, smul_smul, mul_comm]

/-- The eigenvalue sequence of the `a`-th joint eigenvector. -/
def sys (n : ℕ) (a : Idx n) : ℕ → ℂ := fun m => eigenval n a m

/-- **Every eigenvalue sequence is an eigen-sequence of `seqOp n p`, eigenvalue `λ(p)`.** -/
theorem seqOp_eigen (n : ℕ) (a : Idx n) {p : ℕ} (hp : p.Prime) : seqOp n p (sys n a) = eigenval n a p • sys n a := by
  funext m
  simp only [seqOp, LinearMap.coe_mk, AddHom.coe_mk, sys, Pi.smul_apply, smul_eq_mul]
  by_cases hp2 : p = 2
  · subst hp2
    simp only [ne_eq, not_true_eq_false, false_and, if_false, add_zero]
    rw [eigenval_two_mul, mul_comm]
  · have h := eigenval_mul_prime_odd n a (m := m) hp hp2
    by_cases hd : p ∣ m
    · rw [if_pos ⟨hp2, hd⟩]
      rw [if_pos hd] at h
      rw [mul_comm (eigenval n a p), h]
    · rw [if_neg (fun h' => hd h'.2)]
      rw [if_neg hd, add_zero] at h
      rw [add_zero, mul_comm (eigenval n a p), h]

/-- `λ(0) = 0` for `n ≥ 1`: it is the constant coefficient of a cusp form (`exists_form`). -/
theorem eigenval_zero (n : ℕ) (hn : 1 ≤ n) (a : Idx n) : eigenval n a 0 = 0 := by
  obtain ⟨g, hg⟩ := exists_form n hn a
  rw [← hg 0]
  exact CuspFormClass.qExpansion_coeff_zero g one_pos RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two

/-- **The eigenvalues at the primes determine the system**: two unit-invariant joint eigenvectors with the same
`λ(p)` at every prime have the same `λ(m)` for every `m`. -/
theorem eigenval_eq_of_primes (n : ℕ) (hn : 1 ≤ n) (a b : Idx n) (ha : eigenval n a 1 = 1)
    (hb : eigenval n b 1 = 1) (h : ∀ p, p.Prime → eigenval n a p = eigenval n b p) :
    ∀ m, eigenval n a m = eigenval n b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · rw [eigenval_zero n hn a, eigenval_zero n hn b]
      · rw [ha, hb]
    · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨k, hk⟩ := Nat.minFac_dvd m
      set p := m.minFac with hpdef
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, mul_zero] at hk; omega
        · exact h0
      have hkm : k < m := by rw [hk]; exact lt_mul_left hk0 hp.one_lt
      rw [hk]
      by_cases hp2 : p = 2
      · rw [hp2, eigenval_two_mul, eigenval_two_mul, ih k hkm, h 2 Nat.prime_two]
      · have ea := eigenval_mul_prime_odd n a (m := k) hp hp2
        have eb := eigenval_mul_prime_odd n b (m := k) hp hp2
        have hkp : k / p < m := lt_of_le_of_lt (Nat.div_le_self k p) hkm
        rw [ih k hkm, h p hp, ih (k / p) hkp] at ea
        exact add_right_cancel (ea.symm.trans eb)

/-! ## 4. The distinct systems and the lower bound -/

/-- The distinct eigenvalue systems among the unit-invariant joint eigenvectors. -/
def systems (n : ℕ) : Finset (ℕ → ℂ) := (univ.filter fun a : Idx n => eigenval n a 1 = 1).image (sys n)

/-- Their number. -/
def numSystems (n : ℕ) : ℕ := (systems n).card

theorem numSystems_le_invDim (n : ℕ) : numSystems n ≤ invDim n :=
  Finset.card_image_le.trans (card_invariant n).le

theorem mem_systems {n : ℕ} {d : ℕ → ℂ} : d ∈ systems n ↔ ∃ a : Idx n, eigenval n a 1 = 1 ∧ sys n a = d := by
  simp [systems]

/-- **The distinct eigenvalue systems are linearly independent sequences.** -/
theorem linearIndependent_systems (n : ℕ) (hn : 1 ≤ n) :
    LinearIndependent ℂ (fun d : systems n => (d : ℕ → ℂ)) := by
  refine linearIndependent_of_joint (κ := {p : ℕ // p.Prime}) (fun p => seqOp n p.1) _
    (fun d p => (d : ℕ → ℂ) p.1) ?_ ?_ ?_
  · rintro ⟨d, hd⟩ h0
    obtain ⟨a, ha, rfl⟩ := mem_systems.mp hd
    have := congrFun h0 1
    simp only [sys, Pi.zero_apply, ha] at this
    exact one_ne_zero this
  · rintro ⟨d, hd⟩ ⟨p, hp⟩
    obtain ⟨a, ha, rfl⟩ := mem_systems.mp hd
    exact seqOp_eigen n a hp
  · rintro ⟨d, hd⟩ ⟨d', hd'⟩ h
    obtain ⟨a, ha, rfl⟩ := mem_systems.mp hd
    obtain ⟨b, hb, rfl⟩ := mem_systems.mp hd'
    apply Subtype.ext
    funext m
    exact eigenval_eq_of_primes n hn a b ha hb (fun p hp => congrFun h ⟨p, hp⟩) m

/-- **The lower bound**: `dim S_{n+2}(Γ₀(2))` is at least the number of distinct eigenvalue systems among the
unit-invariant joint eigenvectors; their forms (Part C's `exists_form`) are linearly independent. -/
theorem numSystems_le_finrank (n : ℕ) (hn : 1 ≤ n) :
    numSystems n ≤ Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) := by
  have hex : ∀ d : systems n, ∃ g : CuspForm (Gamma0 2) ((n : ℤ) + 2), ∀ m, (qExpansion 1 g).coeff m = d.1 m := by
    rintro ⟨d, hd⟩
    obtain ⟨a, -, rfl⟩ := mem_systems.mp hd
    exact exists_form n hn a
  choose G hG using hex
  have hli : LinearIndependent ℂ G := by
    apply LinearIndependent.of_comp (coeffLin ((n : ℤ) + 2))
    convert linearIndependent_systems n hn using 1
    funext d
    funext m
    exact hG d m
  haveI := CuspForm.finiteDimensional_Gamma0 2 ((n : ℤ) + 2)
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

/-! ## 5. The Sturm bound at level 2 -/

/-- **`[SL₂(ℤ) : Γ₀(2)] = 3`** (`ψ(2) = 3`). -/
theorem index_Gamma0_two : (Gamma0 2).index = 3 := by
  rw [ModularCurve.Gamma0_index, ModularCurve.dedekindPsi_prime Nat.prime_two]

/-- **Sturm at level 2**: a cusp form of weight `k` on `Γ₀(2)` whose coefficients `1, …, ⌊3k/12⌋` vanish is zero. -/
theorem cuspForm_eq_zero_of_coeff {k : ℤ} (f : CuspForm (Gamma0 2) k)
    (h : ∀ m, 1 ≤ m → m ≤ (k * 3).toNat / 12 → (qExpansion 1 f).coeff m = 0) : f = 0 := by
  have h0 := CuspFormClass.qExpansion_coeff_zero f one_pos RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two
  have hF := ModularForm.sturm_bound_Gamma0 2 (CuspForm.toModularFormₗ f) (fun m hm => by
    rw [index_Gamma0_two] at hm
    show (qExpansion 1 (f : ℍ → ℂ)).coeff m = 0
    rcases m with _ | m
    · exact h0
    · exact h (m + 1) (by omega) (by exact_mod_cast hm))
  exact CuspForm.toModularFormₗ_injective (by rw [hF, map_zero])

/-- **Two cusp forms of weight `k` on `Γ₀(2)` that agree in the coefficients `1, …, ⌊3k/12⌋` are equal.** -/
theorem cuspForm_eq_of_coeff {k : ℤ} (f g : CuspForm (Gamma0 2) k)
    (h : ∀ m, 1 ≤ m → m ≤ (k * 3).toNat / 12 → (qExpansion 1 f).coeff m = (qExpansion 1 g).coeff m) : f = g := by
  rw [← sub_eq_zero]
  apply cuspForm_eq_zero_of_coeff
  intro m h1 h2
  rw [← coeffLin_apply, map_sub, Pi.sub_apply, coeffLin_apply, coeffLin_apply, h m h1 h2, sub_self]

/-- **`dim S_k(Γ₀(2)) ≤ ⌊3k/12⌋`**: the coefficients `1, …, ⌊3k/12⌋` are an injective linear map. -/
theorem finrank_le_sturm (k : ℤ) : Module.finrank ℂ (CuspForm (Gamma0 2) k) ≤ (k * 3).toNat / 12 := by
  set B := (k * 3).toNat / 12
  let L : CuspForm (Gamma0 2) k →ₗ[ℂ] (Fin B → ℂ) :=
    (LinearMap.pi fun i : Fin B => LinearMap.proj (R := ℂ) (φ := fun _ : ℕ => ℂ) (i.1 + 1)) ∘ₗ coeffLin k
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply cuspForm_eq_zero_of_coeff
    intro m h1 h2
    have := congrFun hf ⟨m - 1, by omega⟩
    simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply, LinearMap.coe_proj,
      Function.eval, Pi.zero_apply] at this
    rw [show m - 1 + 1 = m by omega] at this
    exact this
  haveI := CuspForm.finiteDimensional_Gamma0 2 k
  have := LinearMap.finrank_le_finrank_of_injective hL
  rwa [Module.finrank_fin_fun] at this

/-- **`dim S_{n+2}(Γ₀(2)) ≤ ⌊(n+2)/4⌋`.** -/
theorem finrank_le_quarter (n : ℕ) :
    Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) ≤ (n + 2) / 4 := by
  have h := finrank_le_sturm ((n : ℤ) + 2)
  have e : ((n : ℤ) + 2) * 3 = ((3 * n + 6 : ℕ) : ℤ) := by push_cast; ring
  rw [e, Int.toNat_natCast] at h
  omega

/-- **The two bounds together**: `numSystems n ≤ dim S_{n+2}(Γ₀(2)) ≤ ⌊(n+2)/4⌋`, `n ≥ 1`. -/
theorem numSystems_le_finrank_le (n : ℕ) (hn : 1 ≤ n) :
    numSystems n ≤ Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) ∧
      Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) ≤ (n + 2) / 4 :=
  ⟨numSystems_le_finrank n hn, finrank_le_quarter n⟩

end RH.EichlerNew

#print axioms RH.EichlerNew.coeffLin_injective
#print axioms RH.EichlerNew.linearIndependent_of_joint
#print axioms RH.EichlerNew.seqOp_eigen
#print axioms RH.EichlerNew.eigenval_eq_of_primes
#print axioms RH.EichlerNew.linearIndependent_systems
#print axioms RH.EichlerNew.numSystems_le_finrank
#print axioms RH.EichlerNew.index_Gamma0_two
#print axioms RH.EichlerNew.cuspForm_eq_zero_of_coeff
#print axioms RH.EichlerNew.cuspForm_eq_of_coeff
#print axioms RH.EichlerNew.finrank_le_sturm
#print axioms RH.EichlerNew.finrank_le_quarter
#print axioms RH.EichlerNew.numSystems_le_finrank_le
